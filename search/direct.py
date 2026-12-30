"""Direct small checks by x,y,z, independent of the square congruence."""
from math import isqrt
from pathlib import Path
from sys import argv
def direct(n):
    bases=[]
    for x in range(1,isqrt(n)+1):
        if x%4==0: continue
        for y in range(1,isqrt(n-x*x)+1):
            if y%4==0 or x%2==y%2==0:continue
            a=x*x+y*y; b=x**4; c=1680*y**3
            for z in range(1,isqrt(n-a)+1):
                q=a+z*z
                if q%8 not in (3,6):continue
                s=isqrt(b+c*z)
                if s*s==b+c*z:bases.append((q,x,y,z,s))
    return sorted(bases)
def audit(n):
    actual=direct(n)
    proposed=[tuple(map(int,l.split())) for l in Path(f'list{n}').read_text().splitlines()]
    assert actual==proposed,(len(actual),len(proposed),(set(actual)^set(proposed)).pop())
    hist={}
    sums={row[0] for row in actual}
    for q in sums:
        for w in range(isqrt(n-q)+1):
            a=q+w*w
            if a%8==7:hist[a]=hist.get(a,0)+1
    assert len(hist)==(n+1)//8
    rows=[l.split() for l in Path(f'cov{n}').read_text().splitlines()]
    assert rows[-1]==['N',str(n),'checked',str(len(hist)),'hits',str(sum(hist.values())),'missing','0']
    got={int(k):(int(cnt),int(last)) for k,cnt,last in rows[:-1] if int(cnt)}
    want={}
    for a,t in hist.items():
        count,prev=want.get(t,(0,0))
        want[t]=(count+1,max(a,prev))
    assert got==want
    print(n,len(actual),len(sums),len(hist),sum(hist.values()),max((x for x,c in hist.items() if c==1),default=0),flush=True)
for s in argv[1:]:audit(int(s))
