import Q484.SignedFull.DirectPsiOrbitDenHeight
import Q484.SignedFull.DirectPsiOrbitDenWindow
import Q484.SignedFull.DirectPsiOrbitDenLoci
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Local Q484.Smooth Q484.AddChange Q484.Mixed NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
open Q484.Crystal Q484.Height Finset Q484.Readout Q484.Scales Filter
variable {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    {Base : Type} [Field Base] [NumberField Base]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]

open Q484.Height.MarkedProjection Q484.CrystalFull
open Q484.Height.ComplexFactor Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open WeierstrassCurve.Affine
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option maxHeartbeats 3500000
theorem psiRawWindowHeight (n : ℕ) {B : Type} [Field B] [NumberField B] (g₂ : PsiAxis I → B) (t : I → B) {L₀ : PsiAxis I → Type} [Fintype (Unit × P L₀)]
    (axis : Sigma L₀ ≃ PairIndex I) {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    (e : Fin d ≃ Col I (PairIndex I)) (eF b a : ℕ) (BF : ℝ) {r : ℕ} (hr : 1 ≤ r)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (extra : ℕ := 0) :
    ∃ H : ℝ, 1 ≤ H ∧ ∃ c : ℕ, Fintype.card (I ⊕ (Bool × Fin 2)) + extra ≤ c ∧ ∀ᶠ i in atTop,
    let m := seq i
    let N := m^(2*r)
    let R := smoothR m
    let Y := (m:ℝ)*R^(b+(a+1+1)+200)
    let q₁ := ⌊(N:ℝ)^ε⌋₊
    ∀ [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra Base F] [IsScalarTower ℚ Base F]
      (_hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)
      {S : Type} [Fintype S],
    let recv := receivingPlaces F place
    ∀ (J : ℕ) (p : S → MvPolynomial (Unit × P L₀) F)
      (j₀ : B →+* F) {E A₀ A₁ K : Type} [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
      [Field K] [Algebra K F] [DecidableEq F]
    (W₀ W₁ : WeierstrassCurve.Affine K)
    (base : E → I → A₁) (mark : ∀ i : I, upperMarks i → A₁)
    (φ₀ : A₀ → WeierstrassCurve.Affine.Point (W₀.baseChange F))
    (φ₁ : A₁ → WeierstrassCurve.Affine.Point (W₁.baseChange F))
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → (I ⊕ (Bool × Fin 2)) → F)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Labels (upperMarks (I:=I)) i → F)


    (P₀ Q : E) (hQ : N • Q = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
    (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (c₀ : I → F) (hc₀ : ∀ i : I, ∀ (j : upperMarks i), gridAffineX W₁ (φ₁ (mark i j)) = (c₀ j.val)⁻¹)
    (gen : (Fin d → ZMod N) → ChosenGenerator I (PairIndex I) → F)
    (hx : ∀ y, gen y (.inl ()) = ((y (e.symm .scalar)).val:F)/N)
    (h₁ : ∀ y l t, gen y (.inr (.inl (.inr (.inl l),t))) =
      manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (fun r z a b =>
        ![vec r z a b (.inr (true,l)),gridAffineX W₁ (φ₁ (b l)),gridAffineY W₁ (φ₁ (b l))] t) y)
    (h₀ : ∀ y l t, gen y (.inr (.inl (.inr (.inr l),t))) =
      manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (fun r z a b =>
        ![vec r z a b (.inr (false,l)),gridAffineX W₀ (φ₀ (a l)),gridAffineY W₀ (φ₀ (a l))] t) y)
    (count : ℕ) (C : ℝ) (hcount : count ≤ c),
    let ok := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (manyNodeDoubleGood base mark)
    let vals := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (manyNodeDoublePhysical W₀ W₁ base mark φ₀ φ₁ vec tor)
    let u := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (rawWindowMoving W₁ base φ₁ vec)
    let τ := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (rawWindowTorus W₁ mark φ₁ tor)
    let raw := fun y => rawPsiPoint (gen y) c₀ (fun j => j.val.1) (fun j => j.val.2) (u y) (τ y)
    let pt := fun y => if ok y then raw y else 0
    let budget := C * (1 + Real.log N + ((⌈R^31⌉₊^2 : ℕ).choose 2 : ℝ))
    ∀ (bounds : ChainNodeBounds e.symm q₁ count R C recv (fun y => ratio (point (ok y) (vals y))))
      (hbudget : budget + Real.log N ≤ R^a)
    (M U : ℝ) (hU : 0 ≤ U)
    (bad : FinitePlace F → Finset (Fin d → ZMod N)) (bad' : InfinitePlace F → Finset (Fin d → ZMod N))
    (bits deg : ℕ) (G₀ : ℝ) (A' : InfinitePlace F → ℝ)
    (ρ : F →+* ℂ) (ii : F) (hii : ρ ii = Complex.I)
    (hdyadic : ∀ u j, ∃ x y : ℤ, (2:F)^bits * (p u).coeff j = (x:F)+(y:F)*ii)
    (hG₀ : 0 ≤ G₀) (hcoeff : ∀ (ψ : F →+* ℂ) u j, ‖ψ ((p u).coeff j)‖ ≤ Real.exp G₀)
    (hE : (deg:ℝ) ≤ (m:ℝ)*R^(b+7)) (hJ : (J:ℝ) ≤ (m:ℝ)*R^(b+7))
    (hsize : G₀+bits*Real.log 2 ≤ (m:ℝ)*R^(b+7))
    (hdeg : ∀ u, (p u).totalDegree ≤ deg)
    (hrec : ∀ (v : ↥(receivingPlaces F place)) y, y ∉ bad v.val →
      let σ := algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
      (∀ j, ‖σ (pt y j)‖ ≤ Real.exp U))
    (hk : U ≤ M) (hiδ : Real.log (8+H+H^2) + 3*U + Real.log q ≤ M)
    (hm : M ≤ R^a)
    (hA' : ∀ v, 0 ≤ A' v) (hAmax : ∀ v, A' v ≤ R^a)
    (hgood : ∀ (v : InfinitePlace F) y, y ∉ bad' v → ∀ j, ‖v.embedding (pt y j)‖ ≤ Real.exp (A' v))
    (ha : ∀ w x, (univ.filter fun a : (I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N) => x + orbitShiftRow e a ∈ bad' w).card * q₁ ≤
      Fintype.card ((I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N)))
    (hb : ∀ w ∈ recv, ∀ x, (univ.filter fun a : (I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N) => x + orbitShiftRow e a ∈ bad w).card * q₁ ≤
      Fintype.card ((I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N))),
    jetRowCosts q place J (fun s y k (_ : Unit) => if ok y then letterCoeff (p s) (rawPsiManyCoord (gen y) n (j₀ ∘ g₂) c₀ (j₀ ∘ t) (fun j => j.val.1) (fun j => j.val.2) e (u y) (τ y) axis) k else 0)
      R c (Y*R^70) (Y*R^70) (Y*R^70) := by

  have prior := psiRawManyFlowMaskedHeight q place n g₂ t axis scale e eF b a BF hr hε hε' extra
  refine Exists.imp (fun H => And.imp_right (Exists.imp (fun c => And.imp_right ?_))) prior
  intro hev
  refine hev.mono ?_
  intro i hi
  intro m N R Y q₁ _ F _ _ _ _ hfield S _ recv J p j₀ E A₀ A₁ K _ _ _ _ _ _
    W₀ W₁ base mark φ₀ φ₁ vec tor P₀ Q hQ basis β₀ β₁ c₀ hc₀ gen hx h₁ h₀ count C hcount
    ok vals u τ raw pt budget bounds hbudget M U hU bad bad' bits deg G₀ A' ρ ii hii hdyadic
    hG₀ hcoeff hE hJ hsize hdeg hrec hk hiδ hm hA' hAmax hgood ha hb
  letI : Fintype (Col I (PairIndex I)) := Fintype.ofEquiv (Fin d) e
  have res :=
    rawWindowChainIdeals W₀ W₁ base mark φ₀ φ₁ vec tor P₀ Q hQ basis β₀ β₁ e c₀ hc₀ gen hx h₁ h₀
      recv bad q₁ count R C bounds
  refine res.elim fun locus h => h.elim fun bad₀ h => h.elim fun D h => h.elim fun L h => ?_
  have agree := h.2.1
  have rest := h.2.2.2
  refine (psiOrbitDenLoci e recv locus bad₀ h.1 h.2.2.1).elim fun loci hl => ?_
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have hprice : budget ≤ R^a := (le_add_of_nonneg_right hlog).trans hbudget
  have hr₀ : ∀ (v : ↥(receivingPlaces F place)) y, y ∉ bad₀ v.val →
      let σ := algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
      (∀ j, ‖σ (pt y j)‖ ≤ Real.exp U) := by
    intro v y hy
    rw [agree v.val v.property] at hy
    exact hrec v y hy
  have hb₀ : ∀ w ∈ recv, ∀ x, (univ.filter fun a : (I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N) => x + orbitShiftRow e a ∈ bad₀ w).card * q₁ ≤
      Fintype.card ((I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N)) := by
    intro v hv x
    rw [agree v hv]
    exact hb v hv x
  have step := hi (F:=F) (S:=S) hfield J p j₀ c₀ (fun j => j.val.1) (fun j => j.val.2) gen u τ ok
  have step₂ := step M U hU bad₀ bad' D L rest.1 rest.2.1 rest.2.2.1 rest.2.2.2.1
  have step₃ := step₂ bits deg G₀ budget A' ρ ii hii hdyadic hG₀ hcoeff hE hJ hsize hdeg hr₀ hk hiδ hm
  have step₄ := step₃ rest.2.2.2.2.1 hprice hA' hAmax hgood
    (fun y => (rest.2.2.2.2.2.1 y).trans hprice) (rest.2.2.2.2.2.2.trans hbudget) ha hb₀ loci
    (fun l h x => (hl.1 l h x).trans hcount) hl.2
  exact step₄
#print axioms psiRawWindowHeight
end Q484.Signed.Direct


