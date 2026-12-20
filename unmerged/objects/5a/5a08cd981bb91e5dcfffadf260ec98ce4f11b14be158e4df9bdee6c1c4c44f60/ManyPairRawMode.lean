import Q484.JointCrystal.ManyPairRawLeft
import Q484.JointCrystal.ManyPairShiftDisc
import Q484.JointCrystal.ManyPairDyadicReady
import Q484.JointCrystal.ManyPairCompat
import Q484.JointCrystal.ManyPairDirections
import Q484.JointCrystal.ManyPairModeData
import Q484.JointCrystal.ManyPairDyadicPrice
open Filter Q484.Division
open Q484.PositiveSection Q484.ChartPhysical Q484.Scales Q484.CompareFull Q484.MovingCompare Q484.QuantTheta
namespace Q484.JointCrystal
open Q484.Height.ComplexFactor
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull Q484.FourierCut MvPolynomial
open Q484.General Q484.Stopping Q484.Corners Q484.Upper Q484.Quant Q484.Mixed Q484.Smooth Q484.Arch
open scoped Classical
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
theorem manyPairRawMode {S : Type} [Fintype S] [DecidableEq S] {n d : ℕ}
    (dPhys b₀ : ℕ) (hdPhys : max (2*n+75) (b₀+3) ≤ dPhys)
    (h : Fin d ≃ Q484.CrystalFull.Letter S)
    (u₀ : Q484.CrystalFull.Frame ℂ) (v₀ : S → Q484.CrystalFull.Frame ℂ)
    (hu : u₀.det ≠ 0) (hv : ∀ i, (v₀ i).det ≠ 0)
    {L : Type} [Field L] [NumberField L]
    (E : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (periods : Option S × Fin 2 → FW.Periods)
    (fw : ∀ i, FW.OneVariable (periods i) {0}) (hadd : ∀ i, FW.Addition (periods i) (E i) i {0})
    (data : FW.ManyModeData E (manyPairIndex h) (manyPairPeriod h u₀ v₀) periods (fun _ => {0}))
    (g₂ : Option S × Fin 2 → L) (ii : L)
    (cc p : ℕ) (hn : 1 ≤ n) (hp : 2 ≤ p) (hv₀ : 1 ≤ b₀)
    (T : ℝ) (hT : ⌈T⌉₊ ≤ dPhys+1) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^(2*n))]
    {F : Type} [Field F] [NumberField F] [Algebra L F]
     (τ : F →ₐ[ℚ] ℂ)
    (ζ : F) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod (m^(2*n)))) (hi : τ (algebraMap L F ii) = Complex.I)
    (h₂ :  ∀ i, τ (algebraMap L F (g₂ i)) = (E i).g₂)
    (r₀ : Fin (2*n) × Fin ⌈(Q484.Scales.X m)^3⌉₊),
    let grid := fun y => Q484.FourierCut.gridPoint (torsionEquiv d (m^(2*n)) y)
    ∀
    (ok : (Fin d → ZMod (m^(2*n))) → Prop) (V : (Fin d → ZMod (m^(2*n))) → Values (F:=F) (fun _ : Option S × Fin 2 => Empty)),
    let pt := fun y => point (ok y) (V y)
    (∀ y, ok y → GridManyValues τ.toRingHom (V y) (manyPairForms h u₀ v₀) E (fun j => (grid y j : ℂ))) →
    ManyDyadicGeometry (m := m) (k := 2*n) (manyPairForms h u₀ v₀) E periods (fun _ => {0}) (fun y => ok y.toAdd) p b₀ ((smoothR m^b₀)⁻¹) →
    ManyPairRawLeft (k:=2*n) (m:=m) τ.toRingHom ζ ii
      (fun i => frameManyW g₂ (fun _ j => Empty.elim j) (manyPairUnit h L i))
      (manyBoxBasis h u₀ v₀) (fun y => pt y.toAdd) (dPhys+9) T (1+2*((cc+2:ℕ):ℝ)) := by
  have hP := manyPairPeriod_unit h u₀ v₀ hu hv
  have ht : max ⌈T⌉₊ (2*n+66+2) + 1 ≤ dPhys+2 := by omega
  let Y := fun (_ : Option S × Fin 2) (j : Empty) => (Empty.elim j : L)
  filter_upwards [
    hpPureManyWideDyadicModel E (manyPairIndex h) (manyPairPeriod h u₀ v₀) (fun _ => false)
      (manyPairForms h u₀ v₀) (manyPairUnit h L) (manyBoxBasis h u₀ v₀) (manyPairCompat h u₀ v₀)
      hP (fun _ j => Empty.elim j) periods (fun _ => {0}) fw hadd data g₂ Y ii
      (2*n) p b₀ (dPhys+2) cc T (by omega) hp hv₀ (by omega) ht,
    manyPairDyadicPrice dPhys b₀ cc] with m model price
  intro nz F _ _ _ τ ζ hζ hi h₂ r₀ grid ok V pt hval hgeo
  obtain ⟨_,_,_,hx,hz,htZ,hg⟩ := manyPairDirections h u₀ v₀ hu hv (L:=L) τ E
  obtain ⟨hpack,hpack',hcost,hdel⟩ := price 0
  have output := model F τ.toRingHom ζ hζ hi h₂ (fun _ j => Empty.elim j) hx hz htZ hg
    (fun y => ok y.toAdd) (fun y => V y.toAdd) _ _ _ hpack hpack' hcost hdel (fun y => hval y.toAdd) hgeo
  exact output.rawLeft r₀
#print axioms manyPairRawMode
end Q484.JointCrystal
