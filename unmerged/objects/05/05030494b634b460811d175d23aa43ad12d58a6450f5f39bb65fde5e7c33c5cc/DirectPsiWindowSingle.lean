import Q484.SignedFull.DirectPsiOrbitWindowBoth
import Q484.SignedFull.DirectPsiWindowSampleCost
import Q484.SignedFull.DirectPsiOrbitRecvScale
import Q484.SignedFull.DirectPsiOrbitWindowMasks
import Q484.SignedFull.DirectPsiOrbitWindowAbstract
import Q484.SignedFull.DirectPsiChainNodeRecv
import Q484.SignedFull.DirectPsiOrbitDenCount
import Q484.SignedFull.DirectPsiDyadicAll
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
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
theorem rawPsiSingleCoord {I J F : Type} [Fintype I] [Field F] [CharZero F] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (x : ChosenGenerator I J → F) (n : ℕ) (g : F) (c t : I → F)
    (row col : J → I) (e : Fin d ≃ Col I J) (u : I → Fin 3 → F) (ρ : J → Bool → F)
    {L : PsiAxis I → Type} (axis : Sigma L ≃ J) :
    rawPsiManyCoord x n (fun _ => g) c t row col e u ρ axis =
    rawPsiCoord x n g c t row col e u ρ axis := by
  have he : rawPsiManyField n (fun _ => g) t row col e = rawPsiField n g t row col e := by
    funext i j
    exact (rawPsiManyField_eq n (fun _ => g) t row col e i j).choose_spec
  unfold rawPsiManyCoord rawPsiCoord
  rw [he]
theorem psiRawWindowSingle (n : ℕ) {B : Type} [Field B] [NumberField B] (g₂ : B) (t : I → B) {L₀ : PsiAxis I → Type} [Fintype (Unit × P L₀)]
    (axis : Sigma L₀ ≃ PairIndex I) {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    (e : Fin d ≃ Col I (PairIndex I)) (eF b a : ℕ) (BF : ℝ) {r : ℕ} (hr : 1 ≤ r)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (extra : ℕ) (ha : 125 ≤ a) :
    ∃ c : ℕ, extra ≤ c ∧ ∀ C : ℝ, 0 ≤ C → ∀ᶠ i in atTop,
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
    ,
    let ok := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (manyNodeDoubleGood base mark)
    let vals := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (manyNodeDoublePhysical W₀ W₁ base mark φ₀ φ₁ vec tor)
    let u := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (rawWindowMoving W₁ base φ₁ vec)
    let τ := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ e (rawWindowTorus W₁ mark φ₁ tor)
    ∀ (U : ℝ) (priced : ChainNodeCostBounds e.symm q U q₁ extra R C recv (fun y => ratio (point (ok y) (vals y))))
    (bits deg : ℕ) (G₀ : ℝ)
    (ρ : F →+* ℂ) (ii : F) (hii : ρ ii = Complex.I)
    (hdyadic : ∀ u j, ∃ x y : ℤ, (2:F)^bits * (p u).coeff j = (x:F)+(y:F)*ii)
    (hG₀ : 0 ≤ G₀) (hcoeff : ∀ u j, ‖ρ ((p u).coeff j)‖ ≤ Real.exp G₀)
    (hE : (deg:ℝ) ≤ (m:ℝ)*R^(b+7)) (hJ : (J:ℝ) ≤ (m:ℝ)*R^(b+7))
    (hsize : G₀+bits*Real.log 2 ≤ (m:ℝ)*R^(b+7))
    (hdeg : ∀ u, (p u).totalDegree ≤ deg)
    ,
    jetRowCosts q place J (fun s y k (_ : Unit) => if ok y then letterCoeff (p s) (rawPsiCoord (gen y) n (j₀ g₂) c₀ (j₀ ∘ t) (fun j => j.val.1) (fun j => j.val.2) e (u y) (τ y) axis) k else 0)
      R c (Y*R^70) (Y*R^70) (Y*R^70) := by

  have prior := psiRawWindowBoth q place n (fun _ => g₂) t axis scale e eF b a BF hr hε hε' extra
  refine prior.elim fun H h => h.2.elim fun c hc => ?_
  have hcount : extra ≤ c := (Nat.le_add_left _ _).trans hc.1
  refine ⟨c,hcount,?_⟩
  intro C hC
  filter_upwards [hc.2,psiWindowSampleCostOfLE scale r C hC ha,psiOrbitRecvFixed scale q H C] with i hi hbudget hM
  intro m N R Y q₁ _ F _ _ _ _ hfield S _ recv J p j₀ E A₀ A₁ K _ _ _ _ _ _
    W₀ W₁ base mark φ₀ φ₁ vec tor P₀ Q hQ basis β₀ β₁ c₀ hc₀ gen hx h₁ h₀
    ok vals u τ U priced bits deg G₀ ρ ii hii hdyadic
    hG₀ hcoeff hE hJ hsize hdeg
  have hM' := hM a (by omega)
  have hu : max U 0 ≤ C := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,h,_⟩ := priced
    exact max_le h hC
  have hraw := hi (F:=F) hfield J p j₀ W₀ W₁ base mark φ₀ φ₁ vec tor P₀ Q hQ basis β₀ β₁ c₀ hc₀ gen hx h₁ h₀ extra C hcount U priced hbudget (R^a)
    bits deg G₀ ρ ii hii hdyadic hG₀ hcoeff hE hJ hsize hdeg (hu.trans hM'.1) (by linarith only [hu,hM'.2.1]) hM'.2.2
  letI : Fintype (Col I (PairIndex I)) := Fintype.ofEquiv (Fin d) e
  refine Eq.mp (congrArg (fun f => jetRowCosts q place J f R c (Y*R^70) (Y*R^70) (Y*R^70)) ?_) hraw
  funext s y k _
  exact congrArg (fun f => if ok y then letterCoeff (p s) f k else 0)
    (rawPsiSingleCoord (gen y) n (j₀ g₂) c₀ (j₀ ∘ t) (fun j => j.val.1) (fun j => j.val.2) e (u y) (τ y) axis)
#print axioms psiRawWindowSingle
end Q484.Signed.Direct
