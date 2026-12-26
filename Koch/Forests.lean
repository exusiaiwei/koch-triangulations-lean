module
public import Koch.Trees
public import Koch.Fusion

@[expose] public section
namespace Koch

abbrev Forest := List Tree

def span : Forest → ℕ
  | [] => 0
  | t :: ts => t.len + span ts

def fits (A : ℕ → ℕ → Prop) : ℕ → Forest → Prop
  | _, [] => True
  | x, t :: ts => t.Fits A x ∧ fits A (x+t.len) ts

def Forest.OK (s : ℕ) (b : Bool) (ts : Forest) : Prop :=
  span ts = 2^s ∧ fits (side s b) 0 ts

theorem seed_ok (b : Bool) : Forest.OK 0 b [.leaf] := ⟨rfl, trivial, trivial⟩

theorem single_ok {s : ℕ} {t : Tree} (h : Forest.OK s true [t]) :
    t.len = 2^s ∧ t.Fits (side s true) 0 := ⟨h.1, h.2.1⟩

structure LocalRule (combine : Bool → Forest → Forest → Finset Forest) : Prop where
  valid {s : ℕ} {b : Bool} {l r z : Forest}
    (hl : Forest.OK s (!b) l) (hr : Forest.OK s (!b) r)
    (hz : z ∈ combine b l r) : Forest.OK (s+1) b z
  unique {s : ℕ} {b : Bool} {l r l' r' z : Forest}
    (hl : Forest.OK s (!b) l) (hr : Forest.OK s (!b) r)
    (hl' : Forest.OK s (!b) l') (hr' : Forest.OK s (!b) r')
    (hz : z ∈ combine b l r) (hz' : z ∈ combine b l' r') : l = l' ∧ r = r'
  weight (b : Bool) (l r : Forest) (f : Test) :
    (∑ z ∈ combine b l r, f z.length) =
      if b then convex l.length r.length f else plus l.length r.length f

end Koch
