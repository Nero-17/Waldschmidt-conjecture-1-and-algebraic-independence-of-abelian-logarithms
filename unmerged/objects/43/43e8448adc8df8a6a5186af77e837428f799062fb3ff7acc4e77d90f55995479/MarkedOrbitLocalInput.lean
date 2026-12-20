import Q484.HeightFull.TwistPrincipalUnit
import Q484.Height.Heisenberg
namespace Q484.HeightFull
open Q484.Height
noncomputable section
variable {p : ℕ} [Fact p.Prime] {I A : Type} [LinearOrder I] [AddCommGroup A]
    (P : I → A) (s d : A → ℚ) (q t : A → ℚ_[p]) (σ : ℚ_[p] → ℚ_[p])

def orbitSmallS (j : PairIndex I) : ℚ := s (P j.val.2)
def orbitDRatio (j : PairIndex I) : ℚ :=
  d (P j.val.1 + P j.val.2) / (d (P j.val.1) * d (P j.val.2))
def orbitΘ (j : PairIndex I) : ℚ_[p] :=
  σ (q (P j.val.1) + q (P j.val.2)) / (σ (q (P j.val.1)) * σ (q (P j.val.2)))
def orbitTq (j : PairIndex I) : ℚ_[p] := t (P j.val.1) * q (P j.val.2)

theorem markedOrbitLocalInput
    (hs : ∀ i, s (P i) ≠ 0)
    (hd : ∀ i, d (P i) ≠ 0) (hd' : ∀ i j, d (P i + P j) ≠ 0)
    (hn : ∀ i, ‖(d (P i) : ℚ_[p])‖ = ‖σ (q (P i))‖)
    (hn' : ∀ i j, ‖(d (P i + P j) : ℚ_[p])‖ = ‖σ (q (P i) + q (P j))‖)
    (ht : ∀ i j, ‖t (P i) * q (P j)‖ ≤ twistRadius p) :
    ∃ S D : PairIndex I → ℚˣ,
      (∀ j, (S j : ℚ) = orbitSmallS P s j) ∧
      (∀ j, (D j : ℚ) = orbitDRatio P d j) ∧
      (∀ j, ((S j : ℚ) : ℚ_[p]) ≠ 0) ∧
      (∀ j, orbitΘ P q σ j ≠ 0) ∧
      (∀ j, ‖orbitTq P q t j‖ ≤ twistRadius p) ∧
      (∀ j, ‖((D j : ℚ) : ℚ_[p]) / orbitΘ P q σ j‖ = 1) ∧
      (∀ j, ((S j : ℚ) : ℚ_[p]) * ((D j : ℚ) : ℚ_[p]) =
        ((orbitSmallS P s j * orbitDRatio P d j : ℚ) : ℚ_[p])) := by
  let S := fun j : PairIndex I => Units.mk0 (orbitSmallS P s j) (hs j.val.2)
  let D := fun j : PairIndex I => Units.mk0 (orbitDRatio P d j)
    (div_ne_zero (hd' _ _) (mul_ne_zero (hd _) (hd _)))
  have eq (j : PairIndex I) : ‖((D j : ℚ) : ℚ_[p])‖ = ‖orbitΘ P q σ j‖ := by
    change ‖(orbitDRatio P d j : ℚ_[p])‖ = _
    simp only [orbitDRatio,orbitΘ,Rat.cast_div,Rat.cast_mul,norm_div,norm_mul,hn,hn']
  have ne (j : PairIndex I) : ‖orbitΘ P q σ j‖ ≠ 0 := by
    rw [← eq]
    exact norm_ne_zero_iff.mpr (Rat.cast_ne_zero.mpr (D j).ne_zero)
  refine ⟨S,D,fun _ => rfl,fun _ => rfl,fun j => Rat.cast_ne_zero.mpr (S j).ne_zero,
    fun j => norm_ne_zero_iff.mp (ne j),fun j => ht _ _,?_,?_⟩
  · intro j
    rw [norm_div,eq,div_self (ne j)]
  · intro j
    rw [Rat.cast_mul]
    rfl
#print axioms markedOrbitLocalInput
end
end Q484.HeightFull
