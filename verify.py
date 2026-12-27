"""Serial verification with a clean project build and pinned external libraries."""
import json, os, platform, sys, shutil, subprocess, time, re, hashlib, resource
from pathlib import Path
from datetime import datetime, timezone
if not __debug__: raise RuntimeError('enable assertions')
os.umask(0o077)
root=Path(__file__).resolve().parent
src=root/'lean'
out=Path(sys.argv[1]).resolve()
out.mkdir()
start=time.monotonic()
def run(args,**kw):
    return subprocess.run(list(map(str,args)),text=True,check=True,**kw)
def read(*args):
    return run(args,stdout=subprocess.PIPE).stdout.strip()
def sha(f): return hashlib.sha256(f.read_bytes()).hexdigest()
print(datetime.now(timezone.utc).isoformat(),platform.machine(),platform.python_version(),read('git','--version'))
os.environ.update(LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',GIT_OPTIONAL_LOCKS='0')
tc=Path(os.environ['LEAN_HOME']).resolve()
packages=Path(os.environ['LEAN_PACKAGES']).resolve()
lock=json.loads((src/'lake-manifest.json').read_bytes())
libs=[]
os.environ.update(PATH=str(tc/'bin')+':'+os.environ['PATH'],LEAN_SYSROOT=str(tc),LEAN_SRC_PATH='')
for name in ('lean','leanchecker','lake'): assert shutil.which(name)==str(tc/'bin'/name)
assert read('lean','--print-prefix')==str(tc)
version=read('lean','--version')
print(version,read('lake','--version'))
assert 'version 4.33.1,' in version
assert (src/'lean-toolchain').read_bytes()==(packages/'mathlib/lean-toolchain').read_bytes()
for dep in lock['packages']:
    p=packages/dep['name']
    assert read('git','-C',p,'rev-parse','HEAD')==dep['rev']
    assert not read('git','-C',p,'status','--porcelain','--untracked-files=no')
    print(dep['name'],dep['rev'])
    lib=p/'.lake/build/lib/lean'
    if lib.exists(): libs.append(lib)
files={p.stem:p for p in sorted(src.glob('*.lean'))}
assert len(files)==25
for lib in libs:
    assert not any((lib/(n+'.olean')).exists() for n in files)
build=out/'build'
build.mkdir()
for d in ('home','tmp','cache'): (out/d).mkdir()
os.environ.update(HOME=str(out/'home'),TMPDIR=str(out/'tmp'),XDG_CACHE_HOME=str(out/'cache'),
                  LEAN_PATH=os.pathsep.join(map(str,[build,*libs])))
for p in files.values(): shutil.copyfile(p,build/p.name)
done=[]
def compile_one(name):
    if name in done: return
    p=files[name]
    for imported in re.findall('^import (\\S+)',p.read_text(),re.M):
        if imported in files: compile_one(imported)
        else: assert imported.startswith('Mathlib.')
    print('lean -j1 -DwarningAsError=true -o',name+'.olean',p.name,sha(p),flush=True)
    run(['lean','-j1','-DwarningAsError=true','-o',name+'.olean',p.name],cwd=build)
    assert (build/(name+'.olean')).is_file() and sha(build/p.name)==sha(p)
    done.append(name)
for name in files: compile_one(name)
assert sorted(done)==sorted(files)
run([sys.executable,'-IB',root/'report.py',out],cwd=build)
with (out/'kernel.txt').open('w') as log:
    for name in files:
        run(['leanchecker','-v',name],cwd=build,stdout=log,stderr=subprocess.STDOUT)
assert (out/'kernel.txt').read_text().splitlines()==['replaying '+n for n in files]
print('kernel replay',len(files),sha(out/'kernel.txt'))
for name in ('controls','validate'): run([sys.executable,'-IB',root/'tests'/(name+'.py')])
text=(build/'Contract.lean').read_text()
assert text.count('4*2^d')==1
(build/'Fault.lean').write_text(text.replace('4*2^d','3*2^d'))
fault=subprocess.run(['lean','-j1','Fault.lean'],cwd=build,capture_output=True,text=True)
assert fault.returncode and 'error:' in fault.stdout and 'mismatch' in fault.stdout.lower(),fault.stdout
print('Fault 4 to 3 rejected',next(l for l in fault.stdout.splitlines() if 'error:' in l))
run(['lean','-j1','-DwarningAsError=true','Contract.lean'],cwd=build)
r=resource.getrusage(resource.RUSAGE_CHILDREN)
print(datetime.now(timezone.utc).isoformat(),'wall',round(time.monotonic()-start,3),'child cpu',r.ru_utime,r.ru_stime,'max child RSS KiB',r.ru_maxrss)
print('PASS')
