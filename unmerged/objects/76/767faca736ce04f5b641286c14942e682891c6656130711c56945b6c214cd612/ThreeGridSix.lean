import Q484.MixedSlots.ThreeGridSeries
import Q484.MixedSlots.ThreeGridChart
import Q484.MixedSlots.ThreeShiftCoords
import Q484.MixedFull.ProductGridBox
namespace Q484.ChartPhysical
open Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {N J m L H bits R : ℕ} [NeZero N] {F A : Type} [Field F] [Fintype A] [DecidableEq A]
local notation "G" => Multiplicative (Fin 6 → ZMod N)
local notation "X" => JetIndex 6 J × G
local notation "I" => JetIndex 6 J × (Fin 6 → Fin N)
local notation "Y" => JetIndex 6 J × A

open MvPolynomial Q484.Local
open Filter Topology

open Q484.MixedSlots Q484.Height Q484.JointCrystal WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

theorem threeGridSix {Vars K D : Type} [Field K] [Algebra K F] [Normal K F] [Algebra K ℂ]
    [Field D] [Algebra K D] [DecidableEq D] [Algebra D ℂ] [Normal K D]
    [Algebra F D] [IsScalarTower K F D] [IsScalarTower K D ℂ] [IsGalois F D]
    {E : Fin 3 → WeierstrassCurve.Affine K}
    (betti : ∀ i, CurveBetti (E i) D) (q : Fin 6 ≃ Fin 3 × Fin 2)
    (U : (F ≃ₐ[K] F) →* (Matrix (Fin 6) (Fin 6) (ZMod N))ˣ)
    (hU : ∀ δ : D ≃ₐ[K] D, (U (δ.restrictNormal F)).val =
      (threeShiftColumn (fun i => (betti i).finiteMatrix N (NeZero.ne N) δ)).submatrix q q)
    (e : G ≃ A) (s : Equiv.Perm A) (budget : 3 * R^40 ≤ N) :
    ∃ values : A → Fin 3 × Bool → F, ∀ φ : F →ₐ[K] ℂ,
    let σ := (IsScalarTower.toAlgHom K D ℂ).comp (IsScalarTower.toAlgHom K F D)
    let coords := threeShiftComplexCoords (N := N) betti q
    ∃ g : (Matrix (Fin 6) (Fin 6) (ZMod N))ˣ, ∃ γ : F ≃ₐ[K] F,
    (∀ z, σ (γ z) = φ z) ∧ g = U γ ∧
    let flat := fun y : A => residuePoint ((e.trans s).symm y).toAdd
    let perm := threeGridAction (e.trans s) g
    ∀ (M V : Matrix (Fin 6) (Fin 6) ℂ) (hVM : V * M = 1)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m^2)
    (x : Vars → F) (P : A → (Fin 6 → ℕ) → MvPolynomial Vars (MvPolynomial (Fin 3 × Bool) K))
    (cut : Finset A)
    (ht : cut.card * R^40 ≤ Fintype.card A)
    {Ω : Set (Fin 6 → ℝ)} {η ε W : ℝ}
    (f : (Fin 6 → ℂ) → ℂ) (hjet : retainedJets Ω η L H bits J (symbolDirections M) f)
    (hε : (Fintype.card X:ℝ)*(1/2:ℝ)^bits ≤ ε)
    (hW : (2*(m:ℝ)^2+1)^6 * 2^H ≤ W)
    (htube : ∀ x ∉ cut, 3 * η ≤ Metric.infDist (gridPoint (flat x)) Ωᶜ)
    (hg : ∀ y, (∀ i, threeShiftComplexPoint betti q (flat (perm y)) i ≠ 0) → 3 * η ≤ Metric.infDist (gridPoint (flat (perm y))) Ωᶜ →
      let c := fun j => (gridPoint (flat (perm y)) j : ℂ)
      AnalyticAt ℂ f c ∧ ∀ᶠ z in 𝓝 (0 : Fin 6 → ℂ),
        HasSum (fun k => eval₂Hom (eval₂Hom (algebraMap K ℂ) (coords (flat (perm y))))
          (φ ∘ x) (P y k) * ∏ i, z i ^ k i) (f (c + ∑ i, z i • symbolDirections M i))),
    let p := Equiv.prodCongr (Equiv.refl (JetIndex 6 J)) e
    let raw := productJet J (fun y k => MvPolynomial.map (eval₂Hom (algebraMap K F) (values y)) (P y k))
    let left := (waveShear ((p.trans (productPerm 6 J s)).trans p.symm) (raw.submatrix p p)).map (eval x)
    let basis := signedColumns J (fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
      (symbolDirections M) (frequency (N := N) (fun i : JetIndex 6 J => i.val))
    ∃ (inv : Matrix I X ℂ) (err : Matrix X X ℂ) (B Z : Matrix I I ℂ),
      inv * basis = 1 ∧ inv * (left.map φ.toRingHom - err) * basis = B + Z ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      Z.rank * R^31 ≤ (2*6+2) * Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W := by
  obtain ⟨values,hvalues⟩ := threeShiftCoords betti q (e.trans s) U hU
  obtain ⟨chart,hc,hk⟩ := threeGridChart (e.trans s) (fun i => q.symm (i,0)) budget
  refine ⟨values,?_⟩
  intro φ σ coords
  obtain ⟨g,γ,hγ,hu,box⟩ := threeGridSeries (Vars := Vars) (J := J) (L := L) (m := m) (R := R)
    (H := H) (bits := bits) σ φ U e s values coords (hvalues φ.toRingHom)
  subst g
  refine ⟨U γ,γ,hγ,rfl,?_⟩
  intro flat perm M V hVM hl hr hn hm x P cut ht Ω η ε W f hjet hε hW htube hg
  refine box M V hVM hl hr hn hm x P chart cut
    (keep := fun y => ∀ i, ((e.trans s).symm y).toAdd (q.symm (i,0)) ≠ 0)
    hc ht f hjet hε hW hk htube ?_
  intro y hy hyt
  exact hg y (threeShiftChart betti q (e.trans s) U hU γ y hy) hyt
#print axioms threeGridSix
end Q484.ChartPhysical
