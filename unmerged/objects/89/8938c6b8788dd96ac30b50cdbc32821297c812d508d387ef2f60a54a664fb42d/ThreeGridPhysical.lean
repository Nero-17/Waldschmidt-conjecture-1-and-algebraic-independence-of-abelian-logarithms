import Q484.MixedSlots.ThreeGridSix
import Q484.MixedSlots.ThreeGridExpansion
import Q484.MixedSlots.ThreeShiftLocal
import Q484.MixedSlots.ThreeGridChart
import Q484.MixedSlots.ThreeShiftCoords
import Q484.MixedFull.ProductGridBox
namespace Q484.ChartPhysical
open Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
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

theorem threeGridPhysical {Vars K D : Type} [Fintype Vars] [Field K] [Algebra K F] [Normal K F] [Algebra K ℂ]
    [Field D] [Algebra K D] [DecidableEq D] [Algebra D ℂ] [Normal K D]
    [Algebra F D] [IsScalarTower K F D] [IsScalarTower K D ℂ] [IsGalois F D]
    {E : Fin 3 → WeierstrassCurve.Affine K}
    (betti : ∀ i, CurveBetti (E i) D) (q : Fin 6 ≃ Fin 3 × Fin 2)
    (hi : ∀ i, LinearIndependent ℝ ![(betti i).Λ (1,0),(betti i).Λ (0,1)])
    (param : ∀ i, threeShiftParam betti hi i)
    (U : (F ≃ₐ[K] F) →* (Matrix (Fin 6) (Fin 6) (ZMod N))ˣ)
    (hU : ∀ δ : D ≃ₐ[K] D, (U (δ.restrictNormal F)).val =
      (threeShiftColumn (fun i => (betti i).finiteMatrix N (NeZero.ne N) δ)).submatrix q q)
    (e : G ≃ A) (s : Equiv.Perm A) (budget : 3 * R^40 ≤ N) :
    ∃ values : A → Fin 3 × Bool → F, ∀ φ : F →ₐ[K] ℂ,
    let σ := (IsScalarTower.toAlgHom K D ℂ).comp (IsScalarTower.toAlgHom K F D)
    ∃ g : (Matrix (Fin 6) (Fin 6) (ZMod N))ˣ, ∃ γ : F ≃ₐ[K] F,
    (∀ z, σ (γ z) = φ z) ∧ g = U γ ∧
    let flat := fun y : A => residuePoint ((e.trans s).symm y).toAdd
    let perm := threeGridAction (e.trans s) g
    ∀ (M V : Matrix (Fin 6) (Fin 6) ℂ) (hVM : V * M = 1)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m^2)
    (x : Vars → F) (W₀ : Fin 6 → Fin 3 × Bool → MvPolynomial (Vars ⊕ (Fin 3 × Bool)) K)
    (p₀ : MvPolynomial (Vars ⊕ (Fin 3 × Bool)) K)
    (cut : Finset A)
    (ht : cut.card * R^40 ≤ Fintype.card A)
    {Ω : Set (Fin 6 → ℝ)} {η ε W : ℝ},
    let f := fun z => eval (Sum.elim (φ ∘ x) (threeShiftEval betti q z)) (MvPolynomial.map (algebraMap K ℂ) p₀)
    ∀ (hjet : retainedJets Ω η L H bits J (symbolDirections M) f)
    (hε : (Fintype.card X:ℝ)*(1/2:ℝ)^bits ≤ ε)
    (hW : (2*(m:ℝ)^2+1)^6 * 2^H ≤ W)
    (htube : ∀ x ∉ cut, 3 * η ≤ Metric.infDist (gridPoint (flat x)) Ωᶜ)
    (hd : ∀ y, (∀ i, threeShiftComplexPoint betti q (flat (perm y)) i ≠ 0) →
      3 * η ≤ Metric.infDist (gridPoint (flat (perm y))) Ωᶜ →
      let c := fun j => (gridPoint (flat (perm y)) j : ℂ)
      ∀ (u : Fin 6 → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun a : ℂ => threeShiftEval betti q (c + ∑ i, (a • u) i • symbolDirections M i) j)
        (∑ i, u i * eval (Sum.elim (φ ∘ x)
          (threeShiftEval betti q (c + ∑ l, (t • u) l • symbolDirections M l)))
          (MvPolynomial.map (algebraMap K ℂ) (W₀ i j))) t),
    let p := Equiv.prodCongr (Equiv.refl (JetIndex 6 J)) e
    let raw := productJet J (fun y k => MvPolynomial.map (eval₂Hom (algebraMap K F) (values y)) (threeGridTaylor W₀ p₀ k))
    let left := (waveShear ((p.trans (productPerm 6 J s)).trans p.symm) (raw.submatrix p p)).map (eval x)
    let basis := signedColumns J (fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
      (symbolDirections M) (frequency (N := N) (fun i : JetIndex 6 J => i.val))
    ∃ (inv : Matrix I X ℂ) (err : Matrix X X ℂ) (B Z : Matrix I I ℂ),
      inv * basis = 1 ∧ inv * (left.map φ.toRingHom - err) * basis = B + Z ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      Z.rank * R^31 ≤ (2*6+2) * Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W := by
  obtain ⟨values,hvalues⟩ := threeGridSix (Vars := Vars) (J := J) (L := L) (m := m) (R := R)
    (H := H) (bits := bits) betti q U hU e s budget
  refine ⟨values,?_⟩
  intro φ σ
  obtain ⟨g,γ,hγ,hu,box⟩ := hvalues φ
  refine ⟨g,γ,hγ,hu,?_⟩
  intro flat perm M V hVM hl hr hn hm x W₀ p₀ cut ht Ω η ε W f hjet hε hW htube hd
  refine box M V hVM hl hr hn hm x (fun _ => threeGridTaylor W₀ p₀) cut ht f hjet hε hW htube ?_
  intro y hy hyt c
  have hex := threeGridExpansion W₀ p₀ (φ ∘ x) (symbolDirections M) c
    (threeShiftEval betti q) (threeShiftLocal betti q hi param (flat (perm y)) hy) (hd y hy hyt)
  have he : threeShiftEval betti q c = threeShiftComplexCoords betti q (flat (perm y)) :=
    funext (threeShiftEval_grid betti q (flat (perm y)))
  exact ⟨hex.1,by rw [← he]; exact hex.2⟩
#print axioms threeGridPhysical
end Q484.ChartPhysical
