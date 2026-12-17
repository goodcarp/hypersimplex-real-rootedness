"""Verify the exact theorem inputs and the shorter signed cover in both directions."""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from math import ceil, floor
import csv, re, argparse
from flint import arb, ctx
from rational6 import require as need
ROOT=Path(__file__).resolve().parent
DATA=ROOT/'data6'
OUT=ROOT.parent/'out'
PRISMS={
    'low':(2,4,129,47,'.00039966'), 'mid':(4,F(11,2),129,205,'.0096138'),
    'six':(F(11,2),6,129,255,'.0012838'),'sixhalf':(6,F(13,2),142,1331,'.000334722'),
    'seven':(F(13,2),7,197,1228,'.000157264'),'sevenhalf':(7,F(15,2),276,1096,'.0000849642'),
    'eight':(F(15,2),8,389,1004,'.0000403667'),'nine':(8,9,788,949,'.0000625503'),
    'ten':(9,10,1636,851,'.000108766'),'forward':(6,7,129,375,'.00094309')}
ZONES={'six':('.00834',183),'seven':('.01095',524),'nine':('.06037',1305),'high':('.78348',12514)}
SCALARS='count-low count-high count-five count-four count-extension count-infinite endpoint zone-radial density density-tail sparse'.split()
LOW=['low-3-23','low-24-45','low-46-64']
DATAFILES=['ranks_2_5_below_64k.csv','certified_pairs.csv','ranks_65_128_below_13k.csv','ranks_65_128_13k_to_22k_partial.csv']
def archive():
    manifest=dict(line.strip().split() for line in (DATA/'inputs6.sha256').read_text('ascii').splitlines())
    tags=SCALARS+['prism-'+t for t in PRISMS]+['zone-'+t for t in ZONES]+LOW
    texts={}
    required=set(DATAFILES)
    for tag in tags:
        names=[n for n in manifest if n in (tag+'-5.txt',tag+'-6.txt')]
        need(len(names)==1,tag)
        name=names[0];required.add(name)
        data=(OUT/name).read_bytes()
        need(sha256(data).hexdigest()==manifest[name],name)
        texts[tag]=data.decode('ascii')
    need(set(manifest)==required,'manifest inventory')
    for name in DATAFILES:
        need(sha256((DATA/name).read_bytes()).hexdigest()==manifest[name],name)
    return texts
def lowranks(texts):
    ranks={}
    for tag in LOW:
        for line in texts[tag].splitlines():
            m=re.fullmatch(r'rank (\d+) c>= (\d+) forward-count (\d+) count-max (0|\[.*?\]) forward (\d+) (\d+) (\[.*?\]) reverse (\d+) (\d+) (\[.*?\])',line)
            need(m,tag)
            k,c,j=map(int,m.groups()[:3])
            need(k not in ranks and c==22 and j==(0 if k<5 else 1 if k<10 else 2),'low rank rule')
            need(arb(m[4])<arb('.99') and int(m[5])>0 and int(m[8])>0 and all(arb(m[i])<arb('.999') for i in (7,10)),line)
            ranks[k]=c
    need(set(ranks)==set(range(3,65)),'low rank cover')
    return ranks
def domains(texts):
    tables=[[],[]]
    for tag,(a,b,mk,ml,marg) in PRISMS.items():
        lines=texts['prism-'+tag].splitlines()
        m=re.fullmatch(r'ratio (\S+) (\S+) ranks >= (\d+) scaled radii (\S+) (\S+) cells (\d+) depth (\d+) least lower (\[.*?\]) greatest upper (\[.*?\])',lines[-1])
        need(m,tag)
        left,right,K,tl,th=map(F,m.groups()[:5])
        need((left,right,K,int(m[6]))==(a,b,mk,ml) and arb(m[8])>arb(marg) and arb(m[9]).is_finite(),tag)
        last=left; leaves=0
        for row in lines[:-1]:
            z=re.fullmatch(r'ratio cell (\S+) (\S+) leaves (\d+)',row)
            need(z and last==F(z[1])<F(z[2]) and int(z[3])>0,row)
            last=F(z[2]);leaves+=int(z[3])
        need(last==right and leaves==ml,'prism tiling')
        cap=8 if left<4 else 5 if left<F(11,2) else 4
        need(tl<=0<th and th*th>=cap and (tl==0 if tag=='forward' else tl<0 and tl*tl>=cap),tag)
        tables[0].append((left,right,K,None))
        if tl<0:tables[1].append((left,right,K,None))
    for tag,(lower,leaves) in ZONES.items():
        row=texts['zone-'+tag].strip()
        z=re.fullmatch(r'signed boxes (\d+) (\d+) (\d+) (\d+) reverse only (True|False) leaves (\d+) minimum (\[.*?\])',row)
        need(z and int(z[6])==leaves and arb(z[7])>arb(lower),tag)
        rect=tuple(map(int,z.groups()[:4]))
        tables[1].append(rect)
        if z[5]=='False':tables[0].append(rect)
    return tables
def coverage(tables,density):
    c_dense,nu_min=density
    for k in range(129,19802):
        for rev,rs in enumerate(tables):
            seg=[(ceil(l*k),floor(h*k)) for l,h,a,b in rs if k>=a and (b is None or k<=b)]
            if c_dense*k<=k*k//nu_min:seg.append((c_dense*k,min(22*k,k*k//nu_min)))
            reach=2*k-1
            for l,h in sorted(seg):
                if l<=reach+1:reach=max(h,reach)
            need(reach>=22*k,('uncovered',k,rev,reach+1))
    for rs in tables:
        lo=F(2)
        for a,b,k,K in sorted([r for r in rs if r[3] is None],key=lambda r:r[:3]):
            if a<=lo and k<=19801:lo=max(lo,b)
        need(lo>=c_dense,'unbounded low-ratio seam')
    need(nu_min*22<=19801 and nu_min*22**2*(-arb(22)).exp()<arb('.001'),'unbounded high-ratio seam')
def read_csv(name):
    pairs=set()
    with (DATA/name).open() as f:
        for row in csv.DictReader(f):
            n,k=int(row['n']),int(row['k']);key=(k,n)
            need(key not in pairs and int(row['D'])==n-ceil(F(n,k)),(name,key))
            if key==(2,4):
                need(name==DATAFILES[0] and row.get('certified')=='0' and not row['min_margin_lower'],'exception')
            else:need(row.get('certified','1')=='1' and F(row['min_margin_lower'])>0,(name,key,'not certified'))
            pairs.add(key)
    return pairs
def strip(lo,hi,lb,ub):
    return {(k,n) for k in range(lo,hi+1) for n in range(lb*k,ub*k)}
def machine(ranks):
    small,other,main,partial=map(read_csv,DATAFILES)
    need(small==strip(2,5,2,64),'small machine strip')
    old={(k,n) for k in range(2,6) for n in range(2*k,121)}-{(2,4)}
    need(other==strip(6,64,2,64)|old,'original machine strip')
    need(main==strip(65,128,2,13),'medium machine strip')
    whole=strip(65,128,13,22)
    need(partial<=whole,'medium high-ratio machine strip')
    missing=whole-partial
    need(not missing or len(missing)==9801,'release complement')
    for k in range(3,129):
        cutoff=ranks[k] if k<=64 else 22
        for n in range(2*k,k*cutoff):
            pair=(k,n)
            need(pair in small or pair in other or pair in main or pair in partial or pair in missing,pair)
    return sorted(missing)
def main():
    ctx.prec=104
    p=argparse.ArgumentParser()
    g=p.add_mutually_exclusive_group()
    g.add_argument('--missing',action='store_true');g.add_argument('--unconditional',action='store_true')
    args=p.parse_args()
    texts=archive();ranks=lowranks(texts);coverage(domains(texts),scalar_bounds(texts));miss=machine(ranks)
    if args.unconditional:need(not miss,('unproved machine pairs',len(miss)))
    if args.missing:
        print('k,n')
        for k,n in miss:print(k,n,sep=',')
    else:
        print('short route: 25 verified input transcripts; both orientations at every rank 129..19801 and the unbounded seams')
        print('low rank: 62 rank certificates, c>=22; rank two exact, exception (n,k)=(4,2)')
        print('machine files: 868 including one exception; 128485 including 455 overlap; 67936;',55584-len(miss))
        print('prospective strip: 55584 total,',len(miss),'missing; every other required pair present')

def scalar_bounds(texts):
    """Read every scalar budget, both orientations of the finite count grids and the density seam."""
    def balls(line,count):
        values=[arb(x) for x in re.findall(r'\[[^\]]+\]',line)]
        need(len(values)==count and all(x.is_finite() for x in values),line)
        return values
    for tag,pref,budget in [('low','3.05','.853'),('five','1.57','.852'),('four','1.4','.778'),
                            ('extension','1.4','.866'),('high','1.4','.866')]:
        lines=texts['count-'+tag].splitlines()
        mass,ratio=balls(lines[0],2)
        need((0<mass<arb('.425') if tag=='low' else mass>arb('.37')) and ratio<arb(pref),tag)
        need(balls(lines[1],1)[0]<arb(budget),tag)
        rows=[re.fullmatch(r'(.+?) (False|True) (\d+(?: \d+)*)',l) for l in lines[2:] if not l.startswith('control')]
        need(rows and all(rows),tag)
        for side in ('False','True'):
            counts=[int(n) for row in rows if row[2]==side for n in row[3].split()]
            need(len(counts)==3 and min(counts)>0,tag+' '+side)
    mass,pref,cost=balls(texts['count-infinite'],3)
    need(mass>arb('.39') and pref<arb('1.4') and cost<arb('.921'),'infinite count')
    upper,small,lower,nt,zt,total=balls(texts['endpoint'].splitlines()[0],6)
    need(min(upper,small)>arb('2.6') and lower>arb('3.65') and nt<arb('.941') and zt>0 and total<arb('.967'),'endpoints')
    radial=texts['zone-radial'].splitlines()
    need(len(radial)==2,'radial row count')
    for row,(lo,hi,limit) in zip(radial,[(6,9,'.44'),(9,22,'.30')]):
        cols=row.split(maxsplit=4)
        need(cols[:3]==['radial',str(lo),str(hi)] and int(cols[3])>0 and balls(row,1)[0]<arb(limit),'signed radial')
    row=texts['sparse']
    m=re.fullmatch(r'high sections leaves (\d+) (\d+) budget (\[.*?\])\n?',row)
    need(m and min(int(m[1]),int(m[2]))>0 and arb(m[3])<arb('.775658'),'sparse')
    first,last=texts['density'].splitlines()
    moment0,moment1,tail=balls(first,3);phase,error,margin=balls(last,3)
    need(moment0<arb('1.237768') and moment1<arb('5.381968') and tail<arb('.087358'),'density moments')
    need(phase<arb('.82409') and error<arb('.42875') and margin>arb('.02093'),'density main')
    rates=balls(texts['density-tail'],3)
    need(all(x<arb(lim) for x,lim in zip(rates,['-.19468','-.10526','-.1'])),'density rates')
    m=re.match(r'c>=(\d+), n>=(\d+) c\^2,',last)
    need(m and min(int(m[1]),int(m[2]))>0,'density region')
    return int(m[1]),int(m[2])

if __name__=='__main__':main()
