import Q484.HeightFull.AbscissaCanonical
import Q484.HeightFull.AbscissaSingle
import Q484.AddChange.Union

namespace Q484.HeightFull
open Q484.Local Q484.AddChange

theorem abscissaPure {G F : Type*} [AddCommGroup G] [Field F] [NumberField F]
    (H : G → ℝ) (nonneg : ∀ x, 0 ≤ H x)
    (scale : ∀ (n : ℕ) x, H (n • x) = (n : ℝ)^2 * H x)
    (parallelogram : ∀ x y, H (x+y) + H (x-y) = 2*H x + 2*H y)
    (P : Bool × Fin 2 → G) (x : Bool × Fin 2 → F) {N : ℕ} {C : ℝ}
    (hN : 0 < N) (torsion : ∀ i, N • P i = 0)
    (hx : ∀ i, affineHeight (fun _ : Unit => x i) ≤ 2*H (P i)+C) :
    jointEnvelope (fun z => ∃ i, x i = z) (4*C) := by
  have hzero : H 0 = 0 := by simpa using scale 0 0
  have h : ∀ i, jointEnvelope (fun z => x i = z) C := by
    intro i
    have hp := (abscissaCanonical H nonneg scale parallelogram (0 : G)
      (P := P i) (R := 0) hN (Nat.zero_le N) (by simpa using torsion i)).1
    apply abscissaSingle
    linarith only [hx i, hp, hzero]
  refine (jointEnvelope_union (family := fun i z => x i = z) h Finset.univ).mono ?_ ?_
  · rintro z ⟨i,hi⟩
    exact ⟨i, Finset.mem_univ _, hi⟩
  · norm_num [Fintype.card_prod]

#print axioms abscissaPure
end Q484.HeightFull
