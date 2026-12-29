# /// script
# dependencies = ["numpy"]
# ///
"""Numerical sanity scan (not part of the proof) of the limiting inequalities in proof.md.

For eps = k/n the proof needs: no (lam, pi, d1, d2) passes both failure tests below (gamma = 0).
A 'surviving' point is a parameter choice that the two-step argument does not exclude.
"""
import numpy as np, sys
def scan(eps, N=60, tol=1e-9):
    surv = []
    for lam in np.linspace(2/3, 1, 21)[1:]:
        sig = lam - 2*eps; eta = 2*eps
        for pi in np.linspace(max(.5, 1-lam/2), lam, 6*N+1)[:-1]:
            tau = lam - pi
            # possible (delta, omega) for a failure set on any U: density >= 1-(tau-delta)/sig, Turan, clique bound
            opts = []
            for d in np.unique(np.r_[np.linspace(0, tau, N+1), np.clip(2-3*pi, 0, tau)]):
                Del = (tau-d)/sig
                if Del >= 1-tol: opts.append((d, Del, 1)); continue
                if d < 2-3*pi-tol: continue                       # an edge of E forces delta >= 2-3pi
                om = int(np.floor((2-pi-d)/(2-2*pi-d)+tol))
                if om >= 2 and Del >= 1/om-tol: opts.append((d, Del, om))
            for d1, Del1, om1 in opts:
                X = (1-Del1)*pi
                xi = min(1, X/eta)
                for d2, Del2, om2 in opts:
                    # largest clique of E2 inside X
                    r = 1
                    if 4-4*pi <= pi+d1+d2+tol: r = max(2, int(np.floor((pi+d1)/(2-2*pi-d2)+tol)))
                    r = min(r, om2)
                    if xi >= 1: need = 1/r
                    elif r == 1 and om2 == 2 and xi >= .5: need = 1-2*xi*(1-xi)
                    else: need = max(1/om2, xi*xi/r)
                    if Del2 >= need-tol: surv.append((lam, pi, d1, d2, om1, om2))
    return surv
for eps in [float(a) for a in sys.argv[1:]] or [.17,.18,.19,.2,.203,.206,.2075,.2085,.21,.22]:
    s = scan(eps); print("eps", eps, "surviving points", len(s), [tuple(round(float(v),4) for v in q) for q in s[:2]], flush=True)
