"""Figures from checks/certificates.json. Needs matplotlib. Every plotted value is recomputed or checked."""
import itertools, json, os, sys
import matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'checks')); sys.dont_write_bytecode = True
from witness import adj, grid, load, check_independent, ALPHA, EDGES
INK, SEC, GRID, AXIS, BLUE, ORANGE = '#191919', '#666666', '#e7e7e7', '#c2c2c2', '#257de0', '#f47230'
plt.rcParams.update({'font.family': 'DejaVu Sans', 'font.size': 10, 'text.color': INK, 'axes.edgecolor': AXIS,
    'axes.labelcolor': SEC, 'xtick.color': SEC, 'ytick.color': SEC, 'svg.hashsalt': 'erdos75',
    'axes.spines.top': False, 'axes.spines.right': False})
def save(fig, name):
    fig.savefig(os.path.join(HERE, name + '.png'), dpi=180, facecolor='white')
    fig.savefig(os.path.join(HERE, name + '.svg'), facecolor='white', metadata={'Date': None}); plt.close(fig)
G = {g['L']: g for g in load()}
for L, g in G.items(): check_independent(g['witness'], L, ALPHA[L])

# 1. a maximum independent set of H_3, one row per triple
L = 3; W = {tuple(x) for x in G[L]['witness']}; V = grid(L)
rows = sorted(V, key=lambda x: (x[1] - x[0], x[0]))
fig, ax = plt.subplots(figsize=(7.6, 7.0))
for r, x in enumerate(rows):
    y = -r - 0.9 * ((x[1] - x[0]).bit_length() - 1); inside = x in W
    c = BLUE if inside else '#a8a8a8'
    ax.plot([x[0], x[2]], [y, y], color=c, lw=2, zorder=2)
    ax.plot(x, [y]*3, 'o', ms=7, mfc=c if inside else 'white', mec=c, mew=1.6, zorder=3)
for i in range(L):
    top = -8*i - 0.9*i
    ax.text(16.0, top - 3.5, f'gap {2**i}', va='center', color=SEC)
ax.set_xticks(range(16)); ax.set_yticks([]); ax.spines['left'].set_visible(False)
ax.set_xlim(-0.6, 17.6); ax.grid(axis='x', color=GRID, lw=.8); ax.set_axisbelow(True)
ax.set_xlabel('ground point')
fig.suptitle(f'A largest independent set in the grid $H_3$: {len(W)} of {len(V)} triples', x=.06, ha='left', fontsize=13)
h = [plt.Line2D([], [], color=BLUE, marker='o', lw=2, label='in the independent set'),
     plt.Line2D([], [], color='#a8a8a8', marker='o', mfc='white', lw=2, label='left out')]
ax.legend(handles=h, loc='upper left', bbox_to_anchor=(0, 1.06), ncol=2, frameon=False)
fig.subplots_adjust(left=.06, right=.97, top=.89, bottom=.08); save(fig, 'independent_set_H3')

# 2. exact maxima against the proved bound
Ls = sorted(G); fig, ax = plt.subplots(figsize=(7.6, 4.6)); xs = list(range(1, 13))
ax.plot(xs, [6 / l for l in xs], color=ORANGE, lw=2, label='proved upper bound, 6/L')
ax.plot(Ls, [ALPHA[l] / (l * 2**l) for l in Ls], 'o', ms=8, color=BLUE, label='exact maximum (L ≤ 5)', zorder=3)
for l in Ls:
    ax.annotate(f'{ALPHA[l]}/{l*2**l}', (l, ALPHA[l] / (l * 2**l)), xytext=(0, -17), textcoords='offset points', ha='center', fontsize=9)
ax.axhline(1, color=SEC, lw=1, ls=(0, (4, 3)))
ax.text(12.1, 1.05, 'whole grid', ha='right', color=SEC, fontsize=9)
ax.annotate('bound first says\nsomething at L = 7', (7, 6/7), xytext=(7.6, 1.75), color=INK, fontsize=9,
            arrowprops=dict(arrowstyle='-', color=SEC, lw=.8))
ax.set_ylim(0, 3.2); ax.set_xlim(.5, 12.4); ax.set_xticks(xs); ax.grid(axis='y', color=GRID, lw=.8); ax.set_axisbelow(True)
ax.set_xlabel('L, number of dyadic gaps'); ax.set_ylabel('share of the grid, α(H$_L$)/(L·2$^L$)')
ax.legend(loc='upper right', framealpha=1, edgecolor='white')
fig.suptitle('Exact finite values and the proved bound for the dyadic grids', x=.09, ha='left', fontsize=13)
fig.text(.09, .015, 'The bound exceeds 3.2 for L = 1. The five exact values do not by themselves show the 1/L decay.', color=SEC, fontsize=8.5)
fig.subplots_adjust(left=.09, right=.97, top=.9, bottom=.17); save(fig, 'grid_maxima')
print('checked and drawn:', {l: (l*2**l, EDGES[l], ALPHA[l]) for l in Ls})
