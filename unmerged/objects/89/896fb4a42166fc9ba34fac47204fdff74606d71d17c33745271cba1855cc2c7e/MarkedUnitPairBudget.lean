import Q484.HeightFull.MarkedUnitPointWindow
import Q484.HeightFull.MarkedUnitPairDivision
import Q484.HeightFull.MarkedUnitPointFields

namespace Q484.HeightFull
open Q484.Height.MarkedUnit Real
open scoped Classical
set_option maxHeartbeats 1600000
variable {F G : Type} [Field F] [CharZero F] [AddCommGroup G] {g₂ g₃ : F}


theorem markedPairBudgetCore
    (p : G →+ (markedShort g₂ g₃).Point) (κ : p.ker ≃+ Additive Fˣ) (W : (markedShort g₂ g₃).Point → G) (hW : ∀ x, p (W x) = x)
    (q : (markedShort g₂ g₃).Point) (t : Fin 3 → (markedShort g₂ g₃).Point)
    (law : ∀ {K : Type} [NormedField K] (τ : F →+* K) (D R H : ℝ), 0 ≤ D →
      ‖(τ (markedY q))⁻¹‖ ≤ exp D →
      (R = 100*exp D ∧ H = log (600^3*1200) + 7*D) ∨
      (IsUltrametricDist K ∧ R = exp D ∧ H = 7*D) →
      pairFactorBound p κ W hW τ (fun z => τ (markedX z)) q t R H)
    (a : Fin 4 → (markedShort g₂ g₃).Point) (d : Fin 4 → Fin 4 → Fin 4 → Fin 4 → (markedShort g₂ g₃).Point) (Dset : Set (markedShort g₂ g₃).Point)
    (works : ∀ (L : Type) [NormedField L] (τ : F →+* L) (B R : ℝ), (R = 100*B ∨ IsUltrametricDist L ∧ R = B) → 1 ≤ B →
      ‖τ (g₂/4)‖ ≤ B → ‖τ g₃‖ ≤ B → (∀ z ∈ Dset, ‖τ (markedX z)‖ ≤ B) →
      let Bad := fun x : (markedShort g₂ g₃).Point => markedPointBad (NumberField.place τ) R x
      ∀ (M H : ℝ), 0 ≤ M → 0 ≤ H →
      (∀ i j k r, |modulus (NumberField.place τ) (sectionConstant p κ W hW
        (a i) (a j) (a k) (d i j k r))| ≤ M) →
      (∀ u w, clears ↑(slopeWindow q t) Bad u → clears ↑(slopeWindow q t) Bad w → clears ↑(slopeWindow q t) Bad (u+w) →
        |modulus (NumberField.place τ) (sectionFactor p κ W hW u w)| ≤ H) →
      ∀ (Y₀ Y : G) (N m : ℕ), 0 < N → m ≤ N → N • Y = m • Y₀ →
      ∃ i j : Fin 4, clears ↑(slopeWindow q t) Bad (p Y₀-a i) ∧ clears ↑(slopeWindow q t) Bad (p Y-a j) ∧
        clears ↑(slopeWindow q t) Bad (a j) ∧
        |modulus (NumberField.place τ) (markedCoordinate p κ W hW Y)| ≤
          |modulus (NumberField.place τ) (sectionUnit p κ (translatedSection W) (translatedSection_proj p W hW)
            (a i) Y₀)| + 2*(M+4*H) +
          |modulus (NumberField.place τ) (sectionFactor p κ W hW (a j) (p Y - a j))|) :
    ∀ (K : Type) [NormedField K] (τ : F →+* K) (D L C : ℝ),
      0 ≤ D → 0 ≤ L → (C = log (600^3*1200) ∨ IsUltrametricDist K ∧ C = 0) →
      ‖τ (g₂/4)‖ ≤ exp D → ‖τ g₃‖ ≤ exp D → ‖(τ (markedY q))⁻¹‖ ≤ exp D →
      (∀ z ∈ Dset, ‖τ (markedX z)‖ ≤ exp D) →
      (∀ w ∈ slopeWindow q t, w ≠ 0 → ‖τ (markedX w)‖ ≤ exp D) →
      (∀ i j k r, |modulus (NumberField.place τ) (sectionConstant p κ W hW
        (a i) (a j) (a k) (d i j k r))| ≤ D) →
      ∀ (Y₀ Y : G) (N m : ℕ), 0 < N → m ≤ N → N • Y = m • Y₀ →
      (∀ i, |modulus (NumberField.place τ) (sectionUnit p κ (translatedSection W)
        (translatedSection_proj p W hW) (a i) Y₀)| ≤ D) →
      p Y ≠ 0 → p Y ≠ q → p Y ≠ -q →
      (∀ w ∈ slopeWindow q t, p Y+w ≠ 0 → ‖τ (markedX (p Y+w))‖ ≤ exp (D+L)) →
      |modulus (NumberField.place τ) (markedCoordinate p κ W hW Y)| ≤ 66*D + 7*L + 9*C := by
  intro K inst τ D L C hD hL place hg hc hr hd hw constants Y₀ Y N m hn hm he base hy hp hm' last
  have sizes : ∃ s : ℝ, 1 ≤ s ∧ 0 ≤ C ∧
      (s = 100 ∧ C = log (600^3*1200) ∨ IsUltrametricDist K ∧ s = 1 ∧ C = 0) := by
    rcases place with rfl | ⟨hu,rfl⟩
    · exact ⟨100,by norm_num,Real.log_nonneg (by norm_num),Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨1,le_rfl,le_rfl,Or.inr ⟨hu,rfl,rfl⟩⟩
  obtain ⟨s,hs,hC,kind⟩ := sizes
  have hle : exp D ≤ exp (D+L) := exp_le_exp.mpr (le_add_of_nonneg_right hL)
  have grow (x : ℝ) : exp x ≤ s * exp x := le_mul_of_one_le_left (exp_pos _).le hs
  have loc (x : ℝ) (hx : 0 ≤ x) (h : exp D ≤ exp x) :
      pairFactorBound p κ W hW τ (fun z => τ (markedX z)) q t (s*exp x) (C+7*x) := by
    apply law τ x _ _ hx (hr.trans h)
    rcases kind with ⟨h₁,h₂⟩ | ⟨hu,h₁,h₂⟩
    · left; rw [h₁,h₂]; exact ⟨rfl,rfl⟩
    · right; rw [h₁,h₂,one_mul,zero_add]; exact ⟨hu,rfl,rfl⟩
  have place' : s*exp D = 100*exp D ∨ IsUltrametricDist K ∧ s*exp D = exp D := by
    rcases kind with ⟨h₁,_⟩ | ⟨hu,h₁,_⟩
    · exact Or.inl (by rw [h₁])
    · exact Or.inr ⟨hu,by rw [h₁,one_mul]⟩
  have even (z : (markedShort g₂ g₃).Point) : τ (markedX (-z)) = τ (markedX z) := by cases z <;> rfl
  have tail : windowAt q t (fun z => τ (markedX z)) (s*exp (D+L)) (p Y) := by
    intro w h hn
    simp only [even]
    exact and_self_iff.mpr ((last w h hn).trans (grow _))
  obtain ⟨i,_,bound⟩ := pairDivision p κ W hW τ (fun z => τ (markedX z)) q t a d
    (s*exp D) (s*exp (D+L)) D (C+7*D) (C+7*(D+L))
    (mul_le_mul_of_nonneg_left hle (zero_le_one.trans hs)) hD (by positivity)
    even (fun w h h' => (hw w h h').trans (grow D))
    (loc D hD le_rfl) (loc (D+L) (add_nonneg hD hL) hle) constants
    (works K τ (exp D) (s*exp D) place' (one_le_exp_iff.mpr hD) hg hc hd)
    Y₀ Y N m hn hm he hy hp hm' tail
  exact bound.trans (by linarith only [base i])

theorem markedPairBudget
    (p : G →+ (markedShort g₂ g₃).Point) (κ : p.ker ≃+ Additive Fˣ) (W : (markedShort g₂ g₃).Point → G) (hW : ∀ x, p (W x) = x)
    (q : (markedShort g₂ g₃).Point) (t : Fin 3 → (markedShort g₂ g₃).Point) (A : (markedShort g₂ g₃).Point) (hA : addOrderOf A = 0)
    (law : ∀ {K : Type} [NormedField K] (τ : F →+* K) (D R H : ℝ), 0 ≤ D →
      ‖(τ (markedY q))⁻¹‖ ≤ exp D →
      (R = 100*exp D ∧ H = log (600^3*1200) + 7*D) ∨
      (IsUltrametricDist K ∧ R = exp D ∧ H = 7*D) →
      pairFactorBound p κ W hW τ (fun z => τ (markedX z)) q t R H) :
    ∃ (a : Fin 4 → (markedShort g₂ g₃).Point) (d : Fin 4 → Fin 4 → Fin 4 → Fin 4 → (markedShort g₂ g₃).Point) (Dset : Set (markedShort g₂ g₃).Point),
      Dset.Finite ∧ 0 ∉ Dset ∧ ∀ (K : Type) [NormedField K] (τ : F →+* K) (D L C : ℝ),
      0 ≤ D → 0 ≤ L → (C = log (600^3*1200) ∨ IsUltrametricDist K ∧ C = 0) →
      ‖τ (g₂/4)‖ ≤ exp D → ‖τ g₃‖ ≤ exp D → ‖(τ (markedY q))⁻¹‖ ≤ exp D →
      (∀ z ∈ Dset, ‖τ (markedX z)‖ ≤ exp D) →
      (∀ w ∈ slopeWindow q t, w ≠ 0 → ‖τ (markedX w)‖ ≤ exp D) →
      (∀ i j k r, |modulus (NumberField.place τ) (sectionConstant p κ W hW
        (a i) (a j) (a k) (d i j k r))| ≤ D) →
      ∀ (Y₀ Y : G) (N m : ℕ), 0 < N → m ≤ N → N • Y = m • Y₀ →
      (∀ i, |modulus (NumberField.place τ) (sectionUnit p κ (translatedSection W)
        (translatedSection_proj p W hW) (a i) Y₀)| ≤ D) →
      p Y ≠ 0 → p Y ≠ q → p Y ≠ -q →
      (∀ w ∈ slopeWindow q t, p Y+w ≠ 0 → ‖τ (markedX (p Y+w))‖ ≤ exp (D+L)) →
      |modulus (NumberField.place τ) (markedCoordinate p κ W hW Y)| ≤ 66*D + 7*L + 9*C := by
  obtain ⟨a,d,Dset,hfin,hnz,works⟩ := markedPointFields p κ W hW
    (↑(slopeWindow q t) : Set (markedShort g₂ g₃).Point) (Finset.finite_toSet _) (slopeWindow_neg q t) A hA
  exact ⟨a,d,Dset,hfin,hnz,markedPairBudgetCore p κ W hW q t law a d Dset works⟩

#print axioms markedPairBudget
end Q484.HeightFull


