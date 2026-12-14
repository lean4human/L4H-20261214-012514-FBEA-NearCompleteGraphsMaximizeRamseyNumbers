import Mathlib

private def containsGraphEdges {V : Type} {N : ℕ}
    (A : V → V → Prop) (C : SimpleGraph (Fin N)) : Prop :=
  ∃ f : V ↪ Fin N, ∀ u v : V, A u v → C.Adj (f u) (f v)

private noncomputable def twoColorRamseyNumber {V : Type}
    (A : V → V → Prop) : ℕ :=
  sInf {N : ℕ | 0 < N ∧ ∀ C : SimpleGraph (Fin N),
    containsGraphEdges A C ∨ containsGraphEdges A Cᶜ}

private def nearCompleteAdj (n t : ℕ) : Option (Fin n) → Option (Fin n) → Prop
  | some u, some v => u ≠ v
  | none, some v => v.val < t
  | some u, none => u.val < t
  | none, none => False

def wishpool_target_prop : Prop :=
  ∀ (m n t v : ℕ), t < n → m = n.choose 2 + t →
    ∀ G : SimpleGraph (Fin v), (∀ u, ∃ w, G.Adj u w) →
      G.edgeSet.ncard = m →
      twoColorRamseyNumber G.Adj ≤ twoColorRamseyNumber (nearCompleteAdj n t)
