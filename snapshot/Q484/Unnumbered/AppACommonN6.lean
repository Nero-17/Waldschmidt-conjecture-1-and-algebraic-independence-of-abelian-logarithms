import Q484.Unnumbered.AppASatN6
import Q484.Unnumbered.AppADistanceN6

namespace Q484.Tensor
open Filter Asymptotics Real

def EqualSideTest.asSublattice {κ : Type} [Fintype κ] [DecidableEq κ]
    {m : ℕ} {z H : ℤ} (w : EqualSideTest κ m z H) : SublatticeSideTest κ m z H :=
  ⟨w.e,w.he,w.N,w.hn,w.S,w.hm,w.h,w.hs,w.enumS,w.hc,w.g,w.M,w.hg,
   w.n,w.B,w.a,w.lin,w.basis,w.T,w.hT,w.index,w.T,w.price,w.s,w.dist⟩

/-- A single sequence works even if the test varies from node to node. -/
theorem appA_common_exceptional {p : ℕ} (hp : p.Prime) :
    ∃ m : ℕ → ℕ, Tendsto (fun t => (m t : ℝ)) atTop atTop ∧
      (∀ t, (m t).Coprime p) ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
        (D : ℕ) (grid : ℕ → Finset ℤ) (passes : ℕ → ℤ → Prop)
        [∀ t, DecidablePred (passes t)],
        (∀ᶠ t in atTop, ∀ z ∈ grid t, |(z : ℝ)| ≤ (m t : ℝ)^D) →
        (∀ᶠ t in atTop, ∀ z ∈ grid t, passes t z →
          let H := (2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1
          Nonempty (SublatticeSideTest κ (m t) z H) ∨
          Nonempty (EqualSideTest κ (m t) z H) ∨
          Nonempty (FWSideTest κ (m t) z H) ∨
          Nonempty (FWDistanceTest κ (m t) z H)) →
        (fun t => ((grid t).filter (passes t)).card : ℕ → ℝ)
          =o[atTop] (fun t => (m t : ℝ)) := by
  obtain ⟨m,hm,hp',h⟩ := sublattice_side_exceptional hp
  refine ⟨m,hm,hp',?_⟩
  intro κ _ _ D grid passes _ hg he
  apply h κ D grid passes hg
  filter_upwards [he] with t ht
  intro z hz hpass
  have hcases := ht z hz hpass
  dsimp only at hcases
  rcases hcases with hs | heq | hside | hdist
  · exact hs
  · obtain ⟨w⟩ := heq
    exact ⟨w.asSublattice⟩
  · obtain ⟨w⟩ := hside
    obtain ⟨v⟩ := w.equalSide
    exact ⟨v.asSublattice⟩
  · obtain ⟨w⟩ := hdist
    obtain ⟨u⟩ := w.toSide
    obtain ⟨v⟩ := u.equalSide
    exact ⟨v.asSublattice⟩

#print axioms appA_common_exceptional
end Q484.Tensor
