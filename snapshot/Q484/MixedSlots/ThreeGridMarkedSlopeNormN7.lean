import Q484.MixedSlots.ThreeGridMovingSlopeLocalN7
import Q484.MixedSlots.ThreeGridMarkedNormN7

namespace Q484.ChartPhysical
open NumberField IsDedekindDomain Q484.MixedSlots WeierstrassCurve.Affine
open scoped NumberField

theorem threeGridMarkedSlopeNormN7 {F A ι : Type} [Field F] [NumberField F]
    (a N : ℕ) (recv : Set (FinitePlace F)) (exc : FinitePlace F → Finset A)
    (z : A → ι → F)
    {M : FinitePlace F → Type} [∀ v, NormedField (M v)]
    [∀ v, IsUltrametricDist (M v)] [∀ v, CharZero (M v)] [∀ v, DecidableEq (M v)]
    (e : ∀ v, F →+* M v) (he : ∀ v x, ‖e v x‖ = v x)
    (data : ∀ v ∉ recv, ∀ g, g ∉ exc v → ∀ i,
      ∃ (W : WeierstrassCurve.Affine (M v)) (T P Q : W.Point) (r : ℝ) (βT βP : M v),
        T ≠ 0 ∧ P ≠ 0 ∧ T ≠ -P ∧ T ≠ P ∧ movingXN7 W T ≠ movingXN7 W P ∧
        (Q = P ∨ Q = -P) ∧ 0 ≤ r ∧ ‖(a:M v)*12*(N:M v)^4‖ * r ≤ 1 ∧
        ‖movingXN7 W T‖ ≤ r^2 ∧ ‖movingXN7 W P‖ ≤ r^2 ∧
        ‖movingXN7 W (T+P)‖ ≤ r^2 ∧ ‖movingXN7 W (T-P)‖ ≤ r^2 ∧
        ‖12*(N:M v)^4*βT‖ ≤ 1 ∧ ‖(a:M v)*βP‖ ≤ 1 ∧
        e v (z g i) = βT + βP -
          (movingYN7 W T - movingYN7 W Q) / (2*(movingXN7 W T - movingXN7 W Q))) :
    ∀ v ∉ recv, ∀ g, g ∉ exc v → ∀ i,
      v.maximalIdeal.valuation F (((a*(12*N^4):ℕ):F) * z g i) ≤ 1 := by
  apply threeGridMarkedNormN7 a N recv exc z e he
  intro v hv g hg i
  obtain ⟨W,T,P,Q,r,t,p,nt,np,ne,nd,hx,hq,hr,hscale,tx,px,sx,dx,ht,hp,law⟩ :=
    data v hv g hg i
  refine ⟨t,p,_,ht,hp,?_,law⟩
  rw [norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hscale
  rcases hq with h | h
  · rw [h]
    exact threeGridMovingSlopeLocalN7 W T P nt np ne hx r hr tx px sx
  · have ex : movingXN7 W (-P) = movingXN7 W P := by
      cases P with
      | zero => exact (np rfl).elim
      | some x y h => rw [Point.neg_some]; rfl
    rw [h]
    exact threeGridMovingSlopeLocalN7 W T (-P) nt (neg_ne_zero.mpr np)
      (by simpa using nd) (by rwa [ex]) r hr tx (by rwa [ex]) (by rwa [← sub_eq_add_neg])

#print axioms threeGridMarkedSlopeNormN7
end Q484.ChartPhysical
