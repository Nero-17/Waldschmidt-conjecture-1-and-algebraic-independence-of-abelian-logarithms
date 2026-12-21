import Q484.HeightComplex.FactorMode
import Q484.HeightComplex.FactorAll

namespace Q484.Height.ComplexFactor
open Q484.CompareFull Q484.QuantTheta MvPolynomial Q484.Smooth
open scoped Matrix
noncomputable section
set_option maxHeartbeats 1000000
variable {d m : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (w : BoundedFrequency d m)
  {I : Type} [Fintype I] {K : I → Type} [∀ i, Fintype (K i)]
  (e : Option ((I × Fin 2) ⊕ Sigma K) ≃ Fin d)

def modeH (i : I) (j : K i) := -w.val (e (some (.inr ⟨i,j⟩)))

theorem modeH_bound (i : I) (j : K i) : (modeH w e i j).natAbs ≤ m := by
  rw [modeH, Int.natAbs_neg]
  exact w.property _

def modeA (i : I) := modeCoeff M w (e (some (.inl (i,0))))
def modeB (i : I) := modeCoeff M w (e (some (.inl (i,1))))

def modeTorColumns : Prop := ∀ (i : I) (j : K i) (k : Fin d),
  M k (e (some (.inr ⟨i,j⟩))) = if k = e (some (.inr ⟨i,j⟩)) then modeTau else 0

theorem mode_split (hM : IsUnit M.det) (htor : modeTorColumns M e)
    (y : Fin d → ℂ) (x : ℂ) (z t : I → ℂ) (γ : ∀ i, K i → ℂ)
    (hx : (M *ᵥ y) (e none) = x)
    (hz : ∀ i, (M *ᵥ y) (e (some (.inl (i,0)))) = z i)
    (ht : ∀ i, (M *ᵥ y) (e (some (.inl (i,1)))) = t i)
    (hg : ∀ i j, (M *ᵥ y) (e (some (.inr ⟨i,j⟩))) = γ i j) :
    sourceModeLinear w y = modeCoeff M w (e none) * x +
      ∑ i, (modeA M w e i * z i + modeB M w e i * t i +
        ∑ j, (modeH w e i j : ℂ) * γ i j) := by
  have hcoef (i : I) (j : K i) :
      modeCoeff M w (e (some (.inr ⟨i,j⟩))) = (modeH w e i j : ℂ) :=
    modeCoeff_torus M w hM _ (htor i j)
  rw [modeCoeff_apply M w hM, ← Equiv.sum_comp e
    (fun j => modeCoeff M w j * (M *ᵥ y) j), Fintype.sum_option, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_sigma]
  simp only [Fin.sum_univ_two, hx, hz, ht, hg, hcoef, modeA, modeB, Finset.sum_add_distrib]
  <;> abel

theorem mode_factor_poly {V : Type} (hM : IsUnit M.det) (htor : modeTorColumns M e)
    (y : Fin d → ℂ) (x : ℂ) (z t ζ : I → ℂ) (γ q F : ∀ i, K i → ℂ)
    (hx : (M *ᵥ y) (e none) = x)
    (hz : ∀ i, (M *ᵥ y) (e (some (.inl (i,0)))) = z i)
    (ht : ∀ i, (M *ᵥ y) (e (some (.inl (i,1)))) = t i)
    (hg : ∀ i j, (M *ᵥ y) (e (some (.inr ⟨i,j⟩))) = γ i j)
    (hne : ∀ i j, F i j ≠ 0) (u v : ∀ i, K i → V) (p : V → ℂ)
    (hu : ∀ i j, p (u i j) = torusY (F i) (q i) (γ i) (t i) j)
    (hv : ∀ i j, p (v i j) = (p (u i j))⁻¹) :
    (∏ i, torusPoly (u i) (v i) (modeH w e i)).totalDegree ≤
      (∑ i, Fintype.card (K i)) * m ∧
    simplexMass (∏ i, torusPoly (u i) (v i) (modeH w e i)) ≤ 1 ∧
    Complex.exp (sourceModeLinear w y) =
      Complex.exp (modeCoeff M w (e none) * x) *
        eval p (∏ i, torusPoly (u i) (v i) (modeH w e i)) *
        ∏ i, (Complex.exp (adjustedB (modeB M w e i) (modeH w e i) (q i) * (t i - ζ i)) *
          elliptic (modeA M w e i) (modeB M w e i) (modeH w e i) (q i) (F i) (z i) (ζ i)) := by
  rw [mode_split M w e hM htor y x z t γ hx hz ht hg]
  obtain ⟨hd, hm, he⟩ := factor_character_poly (modeCoeff M w (e none) * x)
    (modeA M w e) (modeB M w e) z t ζ (modeH w e) q F γ hne u v p hu hv
  refine ⟨hd.trans ?_, hm, he⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun j _ => modeH_bound w e i j))

end
end Q484.Height.ComplexFactor
