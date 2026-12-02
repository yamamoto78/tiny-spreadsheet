import{mkdirSync as m,readdirSync as r,readFileSync as f,writeFileSync as w}from'fs';
const e=process.env,I=e.MAKEFUN_INPUT_DIR||'/input',O=e.MAKEFUN_OUTPUT_DIR||'/output';
const K='VALUE! NUM! DIV/0! N/A REF! NAME? CIRC!'.split(' ').map(c=>({e:'#'+c}));
const G=v=>v?.e!==undefined;
const F=x=>isFinite(x)?x:K[1];
const N=v=>{if(typeof v!='string')return v===null?0:G(v)?v:+v;const m=/^\s*([+-]?(?:\d+\.?\d*|\.\d+)(?:e[+-]?\d+)?)\s*(%?)\s*$/i.exec(v);return m?+m[1]/(m[2]?100:1):K[0];};
const S=v=>typeof v=='string'?v:v===null?'':G(v)?v:v===true?'TRUE':v===false?'FALSE':+v.toPrecision(15)+"";
const B=v=>typeof v=='boolean'?v:G(v)?v:v===null?false:+v===v?+v:{TRUE:true,FALSE:false}[v.toUpperCase()]??K[0];
const R=v=>+v===v?0:typeof v=='string'?1:2;
const M=b=>[0,'',false][R(b)];
const Z=(a,b)=>{if(a===null)a=M(b);if(b===null)b=M(a);const x=R(a),y=R(b);if(x!=y)return x-y;if(x==1)return(a=a.toLowerCase())<(b=b.toLowerCase())?-1:a>b?1:0;return a-b;};
const L=(v,l,t)=>{let f=-1;for(let k=0;k<l.length;k++){const x=l[k];if(x===null||G(x)||R(x)!=R(v))continue;const o=Z(x,v);if(t==0){if(o==0)return k;}else if(o*t<=0)f=k;else break;}return f;};
const U=(a,i)=>a[i][0]();
const D=(a,i)=>{const x=N(U(a,i));return G(x)?x:Math.trunc(x);};
const AR={IF:23,VLOOKUP:34,INDEX:23,MATCH:23,LEFT:12,RIGHT:12,LEN:11,DATE:33,YEAR:11,MONTH:11,DAY:11};
const J=s=>s[0]=="'"?s.slice(1):s=='TRUE'?true:s=='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s;
const V=v=>G(v)?v.e:v===true?'TRUE':v===false?'FALSE':typeof v=='string'?JSON.stringify(v):v===null?'0':v+'';
const bin=(op,a,b)=>{
if(op=='&'){const s=S(a),t=S(b);return G(s)?s:G(t)?t:s+t;}
if('<=>'.includes(op[0])){if(G(a))return a;if(G(b))return b;const o=Z(a,b);return{'=':o==0,'<>':o!=0,'<':o<0,'>':o>0,'<=':o<=0,'>=':o>=0}[op];}
const x=N(a),y=N(b);if(G(x))return x;if(G(y))return y;
if(op=='/')return y==0?K[2]:F(x/y);
if(op=='^'){const p=Math.pow(x,y);return x==0&&y==0||isNaN(p)?K[1]:x==0&&y<0?K[2]:F(p);}
return F(op=='+'?x+y:op=='-'?x-y:x*y);};
const TR=/(?:((?:\d+\.?\d*)|(?:"(?:[^"]|"")*"))|(\$?[A-Z]\$?[1-9]\d?\d?(?::\$?[A-Z]\$?[1-9]\d?\d?)?)|([A-Za-z_][\w.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/g;
let PG;

const run=text=>{
const grid={},forms=[],circ=new Set();
const cv=(c,r)=>{const x=grid[r*32+c];if(!x)return null;if(!x.ast)return x.value;if(circ.has(x))return K[6];
if(x.value==null){try{x.value=x.ast[0]()??0;}catch{x.value=K[0];}}return x.value;};
const cl=(q,c=q[2])=>{const o=[];for(let r=q[1];r<=q[3];r++)for(let cc=q[0];cc<=c;cc++)o.push(cv(cc,r));return o;};
const A=(a,f)=>{const o=[];for(const n of a){const q=n[1];if(q){for(const v of cl(q)){if(G(v))return v;if(+v===v)o.push(v);}}else{const v=N(n[0]());if(G(v))return v;o.push(v);}}return f(o);};
const sd=(a,l)=>{const t=S(U(a,0)),n=a[1]?D(a,1):1;if(G(t))return t;if(G(n))return n;if(n<0)return K[0];return l?t.slice(0,n):n?t.slice(-n):'';};
const pt=(a,k)=>{let n=N(U(a,0));if(G(n))return n;if((n=Math.floor(n))<61||n>2958465)return K[1];const d=new Date((n-25569)*864e5);return[d.getUTCFullYear(),d.getUTCMonth()+1,d.getUTCDate()][k];};
const FN={
SUM:a=>A(a,x=>F(x.reduce((s,v)=>s+v,0))),
AVERAGE:a=>A(a,x=>x.length?F(x.reduce((s,v)=>s+v,0)/x.length):K[2]),
MIN:a=>A(a,x=>x.reduce((m,v)=>v<m?v:m,x[0]??0)),
MAX:a=>A(a,x=>x.reduce((m,v)=>v>m?v:m,x[0]??0)),
COUNT:a=>{let n=0;for(const q of a){const r=q[1];if(r){for(const v of cl(r))if(+v===v)n++;}else{const v=q[0]();if(v!==null&&!G(N(v)))n++;}}return n;},
IF:a=>{const c=B(U(a,0));if(G(c))return c;return c?U(a,1):a[2]?U(a,2):false;},
VLOOKUP:a=>{const v=U(a,0),q=a[1][1],c=D(a,2),p=a[3]?B(U(a,3)):true;if(G(v))return v;if(v===null)return K[3];if(!q)return K[0];if(G(c))return c;if(G(p))return p;if(c<1)return K[0];if(c>q[2]-q[0]+1)return K[4];const k=L(v,cl(q,q[0]),p?1:0);if(k<0)return K[3];return cv(q[0]+c-1,q[1]+k);},
INDEX:a=>{const q=a[0][1];if(!q)return K[0];let r=D(a,1);if(G(r))return r;let c=a[2]?D(a,2):1;if(G(c))return c;if(!a[2]&&q[1]==q[3]&&q[2]>q[0]){c=r;r=1;}if(r<1||c<1)return K[0];if(r>q[3]-q[1]+1||c>q[2]-q[0]+1)return K[4];return cv(q[0]+c-1,q[1]+r-1);},
MATCH:a=>{const v=U(a,0);if(G(v))return v;if(v===null)return K[3];const q=a[1][1];if(!q)return K[0];let t=1;if(a[2]){t=D(a,2);if(G(t))return t;t=Math.sign(t);}if(q[1]!=q[3]&&q[0]!=q[2])return K[3];const k=L(v,cl(q),t);return k<0?K[3]:k+1;},
CONCAT:a=>{let s='';for(const q of a){const r=q[1];for(const v of r?cl(r):[q[0]()]){const t=S(v);if(G(t))return t;s+=t;}}return s;},
LEFT:a=>sd(a,1),
RIGHT:a=>sd(a,0),
LEN:a=>{const t=S(U(a,0));return G(t)?t:t.length;},
DATE:a=>{const p=a.map((_,i)=>D(a,i));const e=p.find(G);if(e)return e;if(p[0]<1900||p[0]>9999)return K[1];const s=Date.UTC(p[0],p[1]-1,p[2])/864e5+25569;return s>=61&&s<=2958465?s:K[1];},
YEAR:a=>pt(a,0),
MONTH:a=>pt(a,1),
DAY:a=>pt(a,2)};
const Q=s=>{
const ts=[],g=s=>[s.charCodeAt(s[0]=='$'?1:0)-64,+s.replace(/\D/g,'')];
for(const m of s.matchAll(TR)){
if(m[1]!=undefined)ts.push(['n',m[1][0]=='"'?m[1].slice(1,-1).replaceAll('""','"'):+m[1]]);
else if(m[2]!=undefined){const p=m[2].split(':'),a=g(p[0]),b=p[1]?g(p[1]):a;ts.push([Math.min(a[0],b[0]),Math.min(a[1],b[1]),Math.max(a[0],b[0]),Math.max(a[1],b[1])]);}
else if(m[3]!=undefined)ts.push(['w',m[3].toUpperCase()]);
else ts.push(['o',m[4]]);}
let j=0;PG=[];
const isO=v=>ts[j]?.[0]=='o'&&ts[j][1]==v;
const PR={'=':1,'<>':1,'<':1,'>':1,'<=':1,'>=':1,'&':2,'+':3,'-':3,'*':4,'/':4,'^':5};
const cx=p=>{let a;
if(isO('-')){j++;const b=cx(9);a=[()=>{const x=N(b[0]());return G(x)?x:-x||0;},null];}
else if(isO('+')){j++;a=cx(9);}
else a=pr();
for(;;){const t=ts[j],q=t&&t[0]=='o'&&PR[t[1]];if(!q||q<p)break;j++;const o=t[1],l=a,r=cx(q+1);a=[()=>bin(o,l[0](),r[0]()),null];}
return a;};
const pr=()=>{const t=ts[j++];if(!t)throw 0;let a;
if(t[0]=='n')a=[()=>t[1],null];
else if(+t[0]==t[0]){PG.push(t);a=[()=>t[0]==t[2]&&t[1]==t[3]?cv(t[0],t[1]):K[0],t];}
else if(t[0]=='w'){if(isO('(')){j++;const b=[];while(!isO(')')){b.push(cx(1));if(!isO(','))break;j++;}if(!isO(')'))throw 0;j++;a=[()=>{const f=FN[t[1]];if(!f)return K[5];const r=AR[t[1]];if(r&&(b.length<(r/10|0)||b.length>r%10))return K[0];return f(b);},null];}else a=[()=>({TRUE:true,FALSE:false}[t[1]]??K[5]),null];}
else if(t[0]=='o'&&t[1]=='('){a=cx(1);if(!isO(')'))throw 0;j++;}
else throw 0;
while(isO('%')){j++;const p=a;a=[()=>{const x=N(p[0]());return G(x)?x:x/100;},null];}
return a;};
const t=cx(1);if(j<ts.length)throw 0;return t;};
for(const line of text.split('\n')){if(!line)continue;const[ref,ct]=line.split('\t');const c={ref,c:ref.charCodeAt(0)-64,r:+ref.slice(1)};
if(ct[0]=='='){try{c.ast=Q(ct.slice(1));}catch{c.ast=[()=>K[5],null];}c.rg=PG;forms.push(c);}else c.value=J(ct);
grid[c.r*32+c.c]=c;}
for(const f of forms){f.dp=[];for(const q of f.rg)for(const h of forms)if(h.c>=q[0]&&h.c<=q[2]&&h.r>=q[1]&&h.r<=q[3])f.dp.push(h);}
for(const f of forms){const s=new Set([f]),q=[...f.dp];while(q.length){const w=q.pop();if(w==f){circ.add(f);break;}if(!s.has(w)){s.add(w);q.push(...w.dp);}}}
return forms.map(f=>f.ref+'\t'+V(cv(f.c,f.r))+'\n').join('');};
r(I).forEach(id=>{try{m(O+'/'+id,{recursive:true});w(O+'/'+id+'/values.txt',run(f(I+'/'+id+'/workbook.txt','utf8')));}catch{}});
