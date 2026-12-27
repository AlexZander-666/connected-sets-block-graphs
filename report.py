"""Export types, definition bodies and transitive axioms from a fresh local build."""
import os,sys,subprocess,re,hashlib
from pathlib import Path
here=Path(__file__).resolve().parent
src=here/'lean'
def names():
    for file in sorted(src.glob('*.lean')):
        ns=[]
        for line in file.read_text().splitlines():
            if line.startswith('namespace '): ns.append(line.split()[1])
            if line.startswith('end '): assert ns.pop()==line.split()[1]
            m=re.match(r'^(?:@\[[^]]+\] )?(?:noncomputable )?(theorem|def|structure|inductive) ([^\s:(]+)',line)
            if m: yield '.'.join(ns+[m[2]]),m[1]
        assert not ns
decls=list(names())
assert len(set(n for n,k in decls))==len(decls)
expected=[l.split()[-1] for l in (src/'Audit.lean').read_text().splitlines() if l.startswith('#print axioms ')]
assert set(expected+['Block20.certified'])=={n for n,k in decls if k=='theorem'} and len(expected)==217
def validate(raw):
    if not raw.endswith('END\n') or raw.count('BEGIN ' )!=len(decls): raise ValueError('record boundary')
    seq=raw[:-4].split('BEGIN ')
    assert seq.pop(0)==''
    assert len(seq)==len(decls)
    for rec,(n,k) in zip(seq,decls):
        start,body=rec.split('\n',1)
        assert start==n and n in body and ' : ' in body,n
        prefix,ax=body.rsplit("'"+n+"'",1)
        assert prefix.strip() and 'error:' not in prefix and 'warning:' not in prefix
        if ax==' does not depend on any axioms\n': continue
        m=re.fullmatch(r' depends on axioms:\s*\[([^\]]+)\]\n',ax)
        assert m and set(re.split(r',\s*',m[1]))<={'propext','Classical.choice','Quot.sound'},n
out=Path(sys.argv[1])
code=['import Contract','set_option pp.fullNames true','set_option pp.proofs false','set_option pp.deepTerms true','set_option pp.maxSteps 1000000']
for n,k in decls:
    code.extend([f'#eval IO.println "BEGIN {n}"',f'#check @{n}'])
    if k!='theorem': code.append(f'#print {n}')
    code.append(f'#print axioms {n}')
code+=['example : Block20.Claim := Block20.certified','#eval IO.println "END"']
(out/'Readback.lean').write_text('\n'.join(code)+'\n')
with (out/'types.txt').open('w') as f:
    subprocess.run(['lean','-j1','-DwarningAsError=true',str(out/'Readback.lean')],stdout=f,stderr=subprocess.STDOUT,check=True)
raw=(out/'types.txt').read_text()
validate(raw)
pin=here/'expected-types.txt'
if pin.is_file():
    ref=pin.read_text()
    def check(r):
        validate(r)
        if r!=ref: raise ValueError('changed readback')
    check(raw)
    for name in ('Block20.Admits','Block20.Split.replace','Block20.simple_extremes'):
        i=raw.index(' : ',raw.index('BEGIN '+name+'\n'))+3
        try: check(raw[:i]+'Prop → '+raw[i:])
        except (ValueError,AssertionError): pass
        else: raise ValueError(name)
    for tampered in (raw[raw.index('BEGIN ',6):],raw[:raw.index('BEGIN ',6)]+raw,raw[:-8],raw.replace('propext','sorryAx',1)):
        try: check(tampered)
        except (ValueError,AssertionError): pass
        else: raise ValueError('mutation accepted')
    print('Exact readback and seven fault controls passed')
print('Declarations',len(decls),'theorems',len(expected)+1,'SHA256',hashlib.sha256(raw.encode()).hexdigest())
