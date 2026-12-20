import Q484.JointCrystal.PairRealRetainedN7
import Q484.JointCrystal.PairWindowJetsN7
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull Q484.FourierCut MvPolynomial
open Q484.Smooth Q484.Arch Q484.Mixed Q484.Corners Q484.Upper Q484.Quant Q484.Crystal Q484.General Q484.Stopping
open scoped Classical
attribute [local instance] weierstrassAction
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

open Q484.CompareFull

theorem pairRealDiscReadoutN7 {S L F : Type} [Fintype S] [DecidableEq S]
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
      (g : F ≃ₐ[L] F) (κ : (ZMod N)ˣ) (ζ : F) 
      (χ₀ : Multiplicative (Fin d → ZMod N) → Multiplicative (Fin d → ZMod N) →* Fˣ)
      (Ω : Set (Fin d → ℝ)) (η : ℝ) (cut H b bad D : ℕ) (rad δ bound C : ℝ),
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
      (Finset.univ.filter (fun y : Fin d → ZMod N => ¬ manyPairValid pts y)).card +
        (Finset.univ.filter (fun z : Fin d → Fin N =>
          Metric.infDist (Q484.FourierCut.gridPoint z) Ωᶜ < 3 * η)).card ≤ bad →
      (∀ u, (q u).totalDegree ≤ D) →
      1 ≤ bound → generatorBalls (A.manyChart E) Ω η rad bound →
      (∀ u, (∑ j ∈ (q u).support,
        ‖τ (algebraMap L F ((q u).coeff j))‖) * bound ^ D ≤ (2 : ℝ)^H) →
      0 < η → 0 < rad → 0 < δ →
      (∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ) →
      0 < cut → 1 ≤ C → 8 * ((b : ℝ) / rad + 2 * b / η) ≤ cut →
      (2 : ℝ)^H * (C * (2 * cut))^J₀ * (4 * (cut : ℝ) + 1)^d ≤ 2^b →
      J₀ + d < b → 2 * Real.pi ≤ C →
      (∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ C) →
      ∀ m : ℕ, cut ≤ m^2 →
      ∃ badSet : Finset (Multiplicative (Fin d → ZMod N)), badSet.card ≤ bad ∧
      (∀ y ∉ badSet, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (x y)) Ωᶜ) ∧
      ∀ u : BoundedFrequency d m₀,
        ∃ w : (Fin d → ℤ) → ℂ,
          (∑ j ∈ retainedModes d cut, ‖w j‖) ≤ (2 * (m : ℝ)^2 + 1)^d * 2^H ∧
          let T := fourierRegister ψ J₀ χ₀ qG hqG M cut w
          (∀ i j, ‖T i j‖ ≤ ((2 * (m : ℝ)^2 + 1)^d * 2^H) * (1 + C * cut)^J₀) ∧
          ∃ D₁ E₁, (U u).map ψ = T + D₁ + E₁ ∧
            D₁.rank ≤ bad * (jetIndices d J₀).card ∧
            ∀ i j, ‖E₁ i j‖ ≤ (1 / 2 : ℝ)^b := by
  intro π grid hp hb hv q g κ ζ χ₀ Ω η cut H b bad D rad δ bound C
  intro x v ψ coeff U R qG hqG he chars budget hD hbound balls mass
  intro hη hrad hδ hu hl ha hcut cost hd hC hdir m hm
  obtain ⟨badSet,hsize,phase,hpoint,jets⟩ :=
    pairRealRetainedN7 (J₀:=J₀) (F:=F) (L:=L) (W:=W) h ρ τ g₂ a A E M h₂ hx hz ht pts B
      hp hb hv q g κ ζ Unit χ₀ Ω η cut H b bad D rad δ bound C he chars budget hD hbound balls
      mass hη hrad hδ hu hl ha hcut cost hd hC hdir
  refine ⟨badSet,hsize,hpoint,?_⟩
  intro u
  exact pairWindowJetsN7 ψ χ₀ qG hqG M x v (phase ()) (symbolDirections_mulVec M)
    (zero_le_one.trans ha) hdir hm badSet hsize hpoint (U u) (jets u) le_rfl le_rfl le_rfl

#print axioms pairRealDiscReadoutN7
end Q484.JointCrystal
