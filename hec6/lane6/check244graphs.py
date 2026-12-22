"""step 3 of verify244.py alone (realising graphs against the formula). usage: check244graphs.py"""
s=open('verify244.py').read(); a=s[:s.index("sU=[s for k")]; b=s[s.index("n=T=0"):]; exec(a+"exc={tuple(map(int,l.split())) for l in open('left244.txt')}\n"+b)
