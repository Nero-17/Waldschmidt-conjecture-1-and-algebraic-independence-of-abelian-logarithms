import Q484.JointCrystal.PairRealAnalyticN7
import Q484.JointCrystal.ManyBoxChartBalls
import Q484.JointCrystal.PairRealPhaseN7
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull Q484.FourierCut MvPolynomial
open Q484.Smooth Q484.Arch Q484.Mixed Q484.Corners Q484.Upper Q484.Quant Q484.Crystal Q484.General Q484.Stopping
open scoped Classical
attribute [local instance] weierstrassAction
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

open Q484.CompareFull

theorem pairRealAnalyticBudgetN7 {S L F : Type} [Fintype S] [DecidableEq S]
    [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F] [IsScalarTower ℚ L F]
    [DecidableEq F] {d N m₀ J₀ : ℕ} [NeZero N]
    {W : Option S → WeierstrassCurve.Affine L}
    (h : Fin d ≃ Q484.CrystalFull.Letter S)
    (ρ : (F ≃ₐ[L] F) →* CoordinateAut (Q484.CrystalFull.Letter S) N)
    (τ : F →ₐ[ℚ] ℂ) (g₂ : Option S × Fin 2 → L)
    (a : Fin d → Frame (fun _ : Option S × Fin 2 => Empty) L)
    (A : FrameForms (fun _ : Option S × Fin 2 => Empty) d)
    (E : Option S × Fin 2 → EllipticChart (fun _ : Option S × Fin 2 => Empty))
    (M : Matrix (Fin d) (Fin d) ℂ)
    (h₂ : ∀ i, τ (algebraMap L F (g₂ i)) = (E i).g₂)
    (hx : ∀ l, A.x (symbolDirections M l) = τ (algebraMap L F (a l).scalar))
    (hz : ∀ i l, A.z i (symbolDirections M l) = τ (algebraMap L F ((a l).z i)))
    (ht : ∀ i l, A.t i (symbolDirections M l) = τ (algebraMap L F ((a l).t i)))
    (pts : (Fin d → ZMod N) → ManyNodePoints W F N)
    (B : (Fin d → ZMod N) → Option S × Fin 2 → F) :
    let π := fun g => (curveBoxTransport (manyNodeBoxMatrix N h (ρ g)).val
      (manyNodeBoxMatrix N h (ρ g)).isUnit).toEquiv
    let grid := fun y => Q484.FourierCut.gridPoint (torsionEquiv d N y)
    ∀ (hp : ∀ g y i j, pts (π g y) i j = torsionTranslate N g (pts y i j))
      (hb : ∀ g, ∀ y, manyPairValid pts y → ∀ i, g (B y i) = B (π g y) i)
      (hv : ∀ y, manyPairValid pts y → GridManyValues τ.toRingHom (manyPairValues pts B y)
        A E (fun j => (grid y j : ℂ)))
      (q : BoundedFrequency d m₀ → MvPolynomial (Unit × P (fun _ : Option S × Fin 2 => Empty)) L)
      (g : F ≃ₐ[L] F) (κ : (ZMod N)ˣ) (ζ : F) (ι : Type)
      (χ₀ : Multiplicative (Fin d → ZMod N) → Multiplicative (Fin d → ZMod N) →* Fˣ)
      (Ω : Set (Fin d → ℝ)) (η : ℝ) (cut H b bad : ℕ),
      let x := fun y : Multiplicative (Fin d → ZMod N) => torsionEquiv d N (π g y.toAdd)
      let v := symbolDirections M
      let ψ := (orbitEmbedding τ g).toRingHom
      let coeff := fun (u : BoundedFrequency d m₀) (y : Multiplicative (Fin d → ZMod N)) =>
        jetAtPoint (denom (fun _ : Option S × Fin 2 => Empty))
          (fun i => frameManyW g₂ (fun _ => Empty.elim) (a i)) q
          (point (manyPairValid pts y.toAdd) (manyPairValues pts B y.toAdd)) u
      let U := fun u => productJet J₀ (coeff u)
      let R := manyNodeBoxMatrix N h (ρ g)
      let qG := curveBoxDual R.val R.isUnit κ
      let hqG := curveBoxDual_bijective R.val R.isUnit κ
      ψ ζ = ZMod.stdAddChar κ.val →
      (∀ y z, (χ₀ y z : F) = ζ ^ (∑ i, y.toAdd i * z.toAdd i).val) →
      ∀ geom : Finset (Fin d → ZMod N),
      (∀ y ∉ geom, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (torsionEquiv d N y)) Ωᶜ) →
      (Finset.univ.filter (fun y : Fin d → ZMod N => ¬ manyPairValid pts y)).card +
        geom.card ≤ bad →
      ∀ (rad bound : ℝ), 0 < η → 0 ≤ rad →
      generatorBalls (A.manyChart E) Ω η rad bound →
      (∀ u, retainedJets Ω η cut H b J₀ v
        (conjugatePolynomial (ψ.comp (algebraMap L F)) (q u) (A.manyChart E))) →
      ∃ badSet : Finset (Multiplicative (Fin d → ZMod N)), badSet.card ≤ bad ∧
      (∀ _ : ι, ∀ y (t : Fin d → ℤ),
        realPhase (Q484.FourierCut.gridPoint (x y)) t =
          ψ (globalShiftChar χ₀ qG hqG (fun i => (t i : ZMod N)) y : F)) ∧
      (∀ y ∉ badSet, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (x y)) Ωᶜ) ∧
      ∀ u : BoundedFrequency d m₀,
        ∃ (c : Multiplicative (Fin d → ZMod N) → (Fin d → ℕ) → F) (f : (Fin d → ℂ) → ℂ),
          U u = shiftedJet (jetIndices d J₀) (globalJetOrder (Multiplicative (Fin d → ZMod N)) d J₀) 1 c ∧
          retainedJets Ω η cut H b J₀ v f ∧
          ∀ y ∉ badSet, ∀ n : Fin d → ℕ, (∑ i, n i) ≤ J₀ →
            ψ (c y n) = holoMultiDeriv v n f (fun i => (Q484.FourierCut.gridPoint (x y) i : ℂ)) /
              ∏ i, ((n i).factorial : ℂ) := by
  intro π grid hp hb hv q g κ ζ ι χ₀ Ω η cut H b bad x v ψ coeff U R qG hqG
  intro he chars geom hgeom budget rad bound hη hr balls retained
  refine pairRealAnalyticN7 (J₀ := J₀) h ρ τ g₂ a A E M h₂ hx hz ht pts B hp hb hv q g κ ζ ι
    χ₀ Ω η cut H b bad he chars ?_ rad bound hη hr balls retained
  refine le_trans ?_ budget
  refine add_le_add le_rfl ?_
  let cutSet := Finset.univ.filter (fun z : Fin d → Fin N =>
      Metric.infDist (Q484.FourierCut.gridPoint z) Ωᶜ < 3 * η)
  have sub : cutSet ⊆ geom.map (torsionEquiv d N).toEmbedding := by
    intro z hz
    refine Finset.mem_map.mpr ⟨(torsionEquiv d N).symm z, ?_, (torsionEquiv d N).apply_symm_apply z⟩
    by_contra hnot
    have hgood := hgeom _ hnot
    rw [Equiv.apply_symm_apply] at hgood
    exact (not_lt.mpr hgood) (Finset.mem_filter.mp hz).2
  simpa only [Finset.card_map] using Finset.card_le_card sub

#print axioms pairRealAnalyticBudgetN7
end Q484.JointCrystal

