import Q484.SignedFull.DirectPsiOrbitWindowMasks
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
theorem psiRawWindowAbstract [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] (n : ℕ) {B : Type} [Field B] [NumberField B] (g₂ : PsiAxis I → B) (t : I → B) {L₀ : PsiAxis I → Type} [Fintype (Unit × P L₀)]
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
      (j₀ : B →+* F) (c₀ : I → F)
      (gen : (Fin d → ZMod N) → ChosenGenerator I (PairIndex I) → F)
      (count : ℕ) (C : ℝ) (hcount : count ≤ c)
      (ok : (Fin d → ZMod N) → Prop)
      (vals : (Fin d → ZMod N) → Values (F:=F) (Labels (upperMarks (I:=I))))
      (u : (Fin d → ZMod N) → I → Fin 3 → F)
      (τ : (Fin d → ZMod N) → PairIndex I → Bool → F),
    let raw := fun y => rawPsiPoint (gen y) c₀ (fun j => j.val.1) (fun j => j.val.2) (u y) (τ y)
    let pt := fun y => if ok y then raw y else 0
    let budget := C * (1 + Real.log N + ((⌈R^31⌉₊^2 : ℕ).choose 2 : ℝ))
    ∀ (sub : ∀ y, ok y → ∀ j, ∃ k, ratio (point (ok y) (vals y)) k = raw y j)
    (U : ℝ) (priced : ChainNodeCostBounds e.symm q U q₁ count R C recv (fun y => ratio (point (ok y) (vals y))))
      (hbudget : budget + Real.log N ≤ R^a)
    (M : ℝ)
    (bits deg : ℕ) (G₀ : ℝ)
    (ρ : F →+* ℂ) (ii : F) (hii : ρ ii = Complex.I)
    (hdyadic : ∀ u j, ∃ x y : ℤ, (2:F)^bits * (p u).coeff j = (x:F)+(y:F)*ii)
    (hG₀ : 0 ≤ G₀) (hcoeff : ∀ u j, ‖ρ ((p u).coeff j)‖ ≤ Real.exp G₀)
    (hE : (deg:ℝ) ≤ (m:ℝ)*R^(b+7)) (hJ : (J:ℝ) ≤ (m:ℝ)*R^(b+7))
    (hsize : G₀+bits*Real.log 2 ≤ (m:ℝ)*R^(b+7))
    (hdeg : ∀ u, (p u).totalDegree ≤ deg)
    (hk : max U 0 ≤ M) (hiδ : Real.log (8+H+H^2) + 3*max U 0 + Real.log q ≤ M)
    (hm : M ≤ R^a),
    jetRowCosts q place J (fun s y k (_ : Unit) => if ok y then letterCoeff (p s) (rawPsiManyCoord (gen y) n (j₀ ∘ g₂) c₀ (j₀ ∘ t) (fun j => j.val.1) (fun j => j.val.2) e (u y) (τ y) axis) k else 0)
      R c (Y*R^70) (Y*R^70) (Y*R^70) := by

  refine Exists.imp (fun H => And.imp_right (Exists.imp (fun c => And.imp_right ?_))) (psiRawManyFlowMaskedHeight q place n g₂ t axis scale e eF b a BF hr hε hε' extra)
  intro hev
  filter_upwards [hev] with i hi
  intro m N R Y q₁ _ F _ _ _ _ hfield S _ recv J p j₀ c₀ gen count C hcount
    ok vals u τ raw pt budget sub U priced hbudget M bits deg G₀ ρ ii hii hdyadic
    hG₀ hcoeff hE hJ hsize hdeg hk hiδ hm
  have res := psiWindowMasks q place e ok vals raw sub priced
  have bounds := res.1
  refine res.2.elim fun bad h => h.elim fun bad' hmask => ?_
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  have hprice : budget ≤ R^a := (le_add_of_nonneg_right hlog).trans hbudget
  have pos : 0 ≤ budget := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hA,hAB,_⟩ := bounds
    exact hA.trans hAB
  have ideals := psiOrbitChainIdeals e ok vals raw sub recv bad q₁ count R C bounds
  refine ideals.elim fun locus h => h.elim fun bad₀ h => h.elim fun D h => h.elim fun L h => ?_
  have rest := h.2.2.2
  refine (psiOrbitDenLoci e recv locus bad₀ h.1 h.2.2.1).elim fun loci hl => ?_
  refine hi (F:=F) hfield J p j₀ c₀ (fun j => j.val.1) (fun j => j.val.2) gen u τ ok
    M (max U 0) (le_max_right _ _) bad₀ bad' D L rest.1 rest.2.1 rest.2.2.1 rest.2.2.2.1
    bits deg G₀ budget (fun _ => budget) ρ ii hii hdyadic hG₀
    (psiDyadic_all ρ ii hii p bits G₀ hdyadic hcoeff) hE hJ hsize hdeg ?_ hk hiδ hm
    rest.2.2.2.2.1 hprice (fun _ => pos) (fun _ => hprice) hmask.2.1
    (fun y => (rest.2.2.2.2.2.1 y).trans hprice) (rest.2.2.2.2.2.2.trans hbudget) hmask.2.2.1 ?_ loci
    (fun l hl' x => (hl.1 l hl' x).trans hcount) hl.2
  · intro v y hy σ j
    rw [h.2.1 v.val v.property] at hy
    exact (hmask.1 v y hy j).trans (Real.exp_le_exp.mpr (le_max_left _ _))
  · intro v hv x
    rw [h.2.1 v hv]
    exact hmask.2.2.2 v hv x
#print axioms psiRawWindowAbstract
end Q484.Signed.Direct
