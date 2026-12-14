import Mathlib

open SimpleGraph

def graphCubic {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v : Fin n, (G.neighborSet v).ncard = 3

def graphMatching {n : ℕ} (G : SimpleGraph (Fin n))
    (M : Finset (Sym2 (Fin n))) : Prop :=
  (M : Set (Sym2 (Fin n))) ⊆ G.edgeSet ∧
    ∀ e ∈ M, ∀ f ∈ M, ∀ v : Fin n, v ∈ e → v ∈ f → e = f

def graphKConnected {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  k < n ∧ ∀ S : Finset (Fin n), S.card < k →
    (G.induce ((S : Set (Fin n))ᶜ)).Connected

def graphRemovable {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (M : Finset (Sym2 (Fin n))) : Prop :=
  graphMatching G M ∧ graphKConnected (G.deleteEdges (M : Set (Sym2 (Fin n)))) k

def probabilityTwoRemovable {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ weight : Finset (Sym2 (Fin n)) → ℝ,
    (∀ M, 0 ≤ weight M) ∧ (∑ M, weight M) = 1 ∧
    (∀ M, 0 < weight M → graphRemovable G 2 M) ∧
    ∀ e ∈ G.edgeSet, ∑ M, (if e ∈ M then weight M else 0) = 2 / 9

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), graphCubic G → G.Connected → G.IsEdgeConnected 3 →
    probabilityTwoRemovable G
