import Q484.MixedFull.MixedGridWordEnvelope
import Q484.MixedFull.PolyFiniteRate
import Q484.PositiveSection.ZeroJetEval
import Q484.QuantFull.PureColumnRow
import Q484.AddChange.IntegerCost
import Q484.MixedFull.MixedDiscWordEnvelope
import Q484.AddChange.Union
import Q484.MixedFull.MixedGridArch
import Q484.MixedFull.MixedOtherWBounds
import Q484.PositiveSection.ZeroDiscBad

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.Readout Q484.Geometry Q484.Local Q484.PositiveSection Q484.ReceivingFull
open Q484.Smooth Q484.Division Q484.Spread MvPolynomial
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private theorem mixedFiniteZeroCoord {l : ℕ} {I F : Type} [Field F] [Fintype I] (j : I) :
    algebraicJet (fun t => zeroWordD (0 : Fin l → I → MvPolynomial I F) t)
      (aeval (0 : I → F)) (X j) = 0 := by
  let D := zeroWordD (0 : Fin l → I → MvPolynomial I F)
  have hz (m : ℕ) (a : Fin m → Fin l) :
      aeval (0 : I → F) (wordDeriv (fun i => D i) a (X j)) = 0 := by
    cases m with
    | zero => simp [wordDeriv]
    | succ m =>
      have hh (n : ℕ) (w : Fin n → Fin l) : wordDeriv (fun i => D i) w 0 = 0 := by
        induction n with
        | zero => rfl
        | succ n ih => rw [wordDeriv, map_zero, ih]
      have h : D (a 0) (X j) = 0 := by simp [D,zeroWordD_apply]
      rw [wordDeriv,h,hh,map_zero]
  funext k
  change algebraicJet (fun i => D i) (aeval (0 : I → F)) (X j) k = 0
  simp [algebraicJet,wordCoefficient,hz]



open Q484.QuantTheta Q484.CompareFull Q484.Main Q484.AddChange
private theorem discFiniteGood {dim n l : ℕ} {T ρ U F : Type} [Field F] [NumberField F] [Fintype ρ]
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (A J : ℕ) (q : U → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (W : Fin l → (Unit ⊕ (Option (Fin dim) × ρ)) →
      MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (d b : ℕ) (H G : ℝ)
    (hd : ∀ u, (q u).totalDegree ≤ d)
    (he : ∀ t j, (W t j).totalDegree ≤ b)
    (hc : jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) H)
    (hw : jointEnvelope (K := F) (fun z => ∃ t j a, (W t j).coeff a = z) G) :
    ∃ f : FinitePlace F → ℝ, (∀ v, 0 ≤ f v) ∧
    (∀ s, coefficientCost s f (fun _ => 0) ≤ zeroDiscHeight ρ dim l A J
      (zeroWordHeight (Unit ⊕ (Option (Fin dim) × ρ)) l (A+J) d b H G)) ∧
    ∀ (v : FinitePlace F) (B : ℝ), 0 ≤ B →
    ∀ (x : Unit ⊕ (Option (Fin dim) × ρ) → F), (∀ i, v (x i) ≤ Real.exp B) →
    ∀ (a : Unit ⊕ (Option (Fin dim) × ρ) → (Fin l → ℕ) → F),
    (∀ i, algebraicJet (fun t => zeroWordD W t) (aeval x) (X i) = a i) →
    ∀ u j m, v ((mixedDiscJet e h (x (.inl ())) A J (letterCoeff (q u) a) j).coeff m) ≤
      Real.exp (f v + B * ((A+J+(d+(A+J)*b) : ℕ) : ℝ)) := by
  obtain ⟨P,hdP,hcP,hp⟩ := zeroWordSection W q (A+J) d b H G hd he hc hw
  obtain ⟨W₁,hw₁,hwdeg,hwcost⟩ := zeroOtherDiscWeight ρ F h A J
  obtain ⟨hdeg,hcost⟩ := zeroDiscCost h A J Sum.inl P _ _ _ hdP hcP W₁ hw₁ hwdeg hwcost
  let R := fun t : U × ((Fin l → ℕ) × ((Fin dim ⊕ (Fin dim × Fin dim)) →₀ ℕ)) =>
    zeroDiscPoly h A J Sum.inl (P t.1) t.2.1 t.2.2
  obtain ⟨f,g,hf,hg,cc,run⟩ := zeroJetEval R _ _ hdeg hcost
  refine ⟨f,hf,?_,?_⟩
  · intro s
    refine le_trans ?_ (cc s)
    simp only [coefficientCost,mul_zero,Finset.sum_const_zero,add_zero]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun w _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hg w))
  intro v B hB x hx a ha u j m
  refine mixedDiscJet_finite e h _ A J _ j v _ (Real.exp_pos _).le ?_ m
  intro c
  have hh := (run x).2.1 v B hB hx (u,j,c)
  change v (eval x (zeroDiscPoly h A J Sum.inl (P u) j c)) ≤ _ at hh
  rw [zeroDiscEval h A J Sum.inl (P u) j c x (letterCoeff (q u) a) (fun k => hp u k x a ha)] at hh
  exact hh

variable {n dim l N : ℕ} [NeZero N] {T U : Type}
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    {K F : Type} [Field K] [Field F] [Algebra K F] [NumberField F]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (A J : ℕ)
    (q : U → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)

local notation "Σ₀" => Unit ⊕ (Option (Fin dim) × ρ)
local notation "Y₀" => FullGrid (Fin n ⊕ T) N

theorem mixedGridFinite [Fintype T] [DecidableEq T] {m : ℕ}
    (ιe : Fin l ≃ Letter (Fin n ⊕ T)) (freq : U → BoundedFrequency l m)
    (bad : FinitePlace F → Finset (Y₀)) :
    letI := (sectionConstants C).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (P : Fin n → ρ → MvPolynomial ρ K),
    (∀ a j, aeval C.coord (P a j) = D a (C.coord j)) →
    let W := fun a u => MvPolynomial.map (algebraMap K F) (mixedOtherW e h P a u)
    ∀ (d b : ℕ) (H G B : ℝ),
    (∀ u, (q u).totalDegree ≤ d) →
    (∀ t j, (W t j).totalDegree ≤ b) →
    jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) H →
    jointEnvelope (K := F) (fun z => ∃ t j a, (W t j).coeff a = z) G →
    (∃ β : FinitePlace F → ℝ, (∀ v, 0 ≤ β v) ∧ (∀ s, coefficientCost s β (fun _ => 0) ≤ B) ∧
      ∀ v y, y ∉ bad v → ∀ i, v (mixedGridTuple e C label y i) ≤ Real.exp (β v)) →
    let P₁ := fun u y => Q484.Mixed.jetConvolution (fun j => mixedGridPolynomial e h C
      (fun a => D a) label y A (max J (∑ i, j i)) (q u) j) (fun k =>
      (MvPolynomial.C : F →+* MvPolynomial (Fin n ⊕ T) F) (torusJet
        (pureColumnValue e label y) (pureColumnFreq e ιe (freq u))
        (fun i => (pureColumnWeight e ιe (freq u) i : F)) k))
    ∃ f : FinitePlace F → ℝ, (∀ v, 0 ≤ f v) ∧
      (∀ s, coefficientCost s f (fun _ => 0) ≤ 2 * zeroDiscHeight ρ dim l A J
        (zeroWordHeight (Σ₀) l (A+J) d b H G) +
        B * ((A+J+(d+(A+J)*b) : ℕ) : ℝ) + Real.log (J.factorial : ℝ)) ∧
      ∀ v u y, y ∉ bad v → ∀ k, (∑ i, k i) ≤ J → ∀ m, v ((P₁ u y k).coeff m) ≤ Real.exp (f v) := by
  let _ := (sectionConstants C).toAlgebra
  intro D P hp W d b H G B hd he hc hw hx P₁
  obtain ⟨β,hβ,cβ,hx⟩ := hx
  obtain ⟨f,hf,cf,rf⟩ := discFiniteGood e h A J q W d b H G hd he hc hw
  have hw0 : jointEnvelope (K := F) (fun z => ∃ t j a,
      ((0 : Fin l → (Σ₀) → MvPolynomial (Σ₀) F) t j).coeff a = z) G := by
    obtain ⟨s,g,hs,hg,_,_,cost⟩ := hw
    refine ⟨s,g,hs,hg,?_,?_,cost⟩
    · rintro v _ ⟨t,i,a,rfl⟩; simp <;> positivity
    · rintro v _ ⟨t,i,a,rfl⟩; simp <;> positivity
  obtain ⟨g,hg,cg,rg⟩ := discFiniteGood e h A J q 0 d b H G hd (by simp) hc hw0
  let r := ((A+J+(d+(A+J)*b) : ℕ) : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  refine ⟨fun v => f v + g v + β v * r + Real.log ((v (J.factorial : F))⁻¹),
    fun v => add_nonneg (add_nonneg (add_nonneg (hf v) (hg v)) (mul_nonneg (hβ v) hr))
      (integerLog_nonneg _ v),?_,?_⟩
  · intro s
    have hh := add_le_add (add_le_add (add_le_add (cf s) (cg s))
      (mul_le_mul_of_nonneg_right (cβ s) hr)) (integerCost_le J.factorial (Nat.factorial_pos _) s)
    rw [two_mul]
    simp only [coefficientCost,mul_zero,Finset.sum_const_zero,add_zero,add_div,Finset.sum_add_distrib,
      mul_div_right_comm (β _) r,Finset.sum_mul,r] at hh ⊢
    exact hh
  intro v u y hy k hk a
  have hfac : 0 < v (J.factorial : F) := v.val.pos (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero J))
  rw [Real.exp_add,Real.exp_log (inv_pos.mpr hfac)]
  let P₀ := fun u y (j : Fin l → ℕ) => mixedGridPolynomial e h C (fun a => D a) label y A
    (max J (∑ i,j i)) (q u) j
  refine pureColumnRowFinite e ιe label freq P₀ v u y ?_ k hk a
  intro j hj m
  unfold P₀
  rw [max_eq_left hj]
  let Y := fun i : Option (Fin dim) => (gridBlock 0 label y (i.map e)).1
  let x := (y.1.val : F) / N
  by_cases keep : mixedKeep C Y
  · have ht : ∀ i, v (mixedTuple C x Y keep i) ≤ Real.exp (β v) := by
      intro i
      have h₁ := hx v y hy i
      simpa only [mixedGridTuple,Y,x,dif_pos keep] using h₁
    exact (rf v _ (hβ v) _ ht _ (mixedCoordJet e h C D P hp x Y keep) u j m).trans
      (Real.exp_le_exp.mpr (add_le_add_left (le_add_of_nonneg_right (hg v)) _))
  · change v ((mixedDiscJet e h x A J (letterCoeff (q u)
        (mixedCoordinates e h C (fun i => D i) x Y)) j).coeff m) ≤ _
    rw [mixedCoordinates, dite_eq_right keep, mixedDiscJet, zeroDiscBad h x 0]
    exact (rg v _ (hβ v) 0 (by intros; simp; positivity) 0 mixedFiniteZeroCoord u j m).trans
      (Real.exp_le_exp.mpr (add_le_add_left (le_add_of_nonneg_left (hf v)) _))

end
end Q484.Mixed
