import Q484.MixedSlots.ThreeGridSeries
import Q484.MixedFull.ProductGridBox
namespace Q484.ChartPhysical
open Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency true
variable {d N J m L H bits R : ℕ} [NeZero N] {F A : Type} [Field F] [Fintype A] [DecidableEq A]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "X" => JetIndex d J × G
local notation "I" => JetIndex d J × (Fin d → Fin N)
local notation "Y" => JetIndex d J × A

open MvPolynomial Q484.Local
open Filter Topology Matrix

theorem threeGridCenterJetN6 {Vars ι : Type} {K : Type} [Field K] [Algebra K F] [Normal K F] [Algebra K ℂ]
    (σ φ : F →ₐ[K] ℂ)
    (U : (F ≃ₐ[K] F) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (e : G ≃ A) (s : Equiv.Perm A) (values : A → ι → F) (coords : (Fin d → Fin N) → ι → ℂ)
    (hcoords : ∀ γ : F ≃ₐ[K] F, (∀ z, σ (γ z) = φ z) → ∀ y i,
      φ (values y i) = coords (residuePoint ((e.trans s).symm
        (threeGridAction (e.trans s) (U γ) y)).toAdd) i) :
    ∃ g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ, ∃ γ : F ≃ₐ[K] F,
    (∀ z, σ (γ z) = φ z) ∧ g = U γ ∧
    let flat := fun y : A => residuePoint ((e.trans s).symm y).toAdd
    let perm := threeGridAction (e.trans s) g
    ∀ (tangent : Matrix (Fin d) (Fin d) ℂ) (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars K)) (x : Vars → ℤ),
    let M := (tangent * matrix.map (eval₂Hom (algebraMap K ℂ) (fun a => (x a : ℂ))))ᵀ
    ∀ (V : Matrix (Fin d) (Fin d) ℂ) (hVM : V * M = 1)
    (hl : 0 < L) (hr : 0 < R) (hn : L * R ^ 40 ≤ N) (hm : L ≤ m^2)
    (P : A → (Fin d → ℕ) → MvPolynomial Vars (MvPolynomial ι K))
    (chart cut : Finset A) {keep : A → Prop}
    (hc : chart.card * R^40 ≤ Fintype.card A) (ht : cut.card * R^40 ≤ Fintype.card A)
    {Ω : Set (Fin d → ℝ)} {η ε W : ℝ}
    (f : (Fin d → ℂ) → ℂ) (hjet : retainedJets Ω η L H bits J (symbolDirections M) f)
    (hε : (Fintype.card X:ℝ)*(1/2:ℝ)^bits ≤ ε)
    (hW : (2*(m:ℝ)^2+1)^d * 2^H ≤ W)
    (hk : ∀ x ∉ chart, keep x)
    (htube : ∀ x ∉ cut, 3 * η ≤ Metric.infDist (gridPoint (flat x)) Ωᶜ)
    (hg : ∀ y, keep y → 3 * η ≤ Metric.infDist (gridPoint (flat (perm y))) Ωᶜ →
      let c := fun j => (gridPoint (flat (perm y)) j : ℂ)
      AnalyticAt ℂ f c ∧ ∀ᶠ z in 𝓝 (0 : Fin d → ℂ),
        HasSum (fun k => eval₂Hom (eval₂Hom (algebraMap K ℂ) (coords (flat (perm y))))
          (fun a => (x a : ℂ)) (P y k) * ∏ i, z i ^ k i) (f (c + ∑ i, z i • symbolDirections M i))),
    let p := Equiv.prodCongr (Equiv.refl (JetIndex d J)) e
    let raw := productJet J (fun y k => MvPolynomial.map (eval₂Hom (algebraMap K F) (values y)) (P y k))
    let left := (waveShear ((p.trans (productPerm d J s)).trans p.symm) (raw.submatrix p p)).map (eval (fun a => (x a : F)))
    let basis := signedColumns J (fun x : G => gridPoint (residuePoint (g.val.mulVec x.toAdd)))
      (symbolDirections M) (frequency (N := N) (fun i : JetIndex d J => i.val))
    ∃ (inv : Matrix I X ℂ) (err : Matrix X X ℂ) (B Z : Matrix I I ℂ),
      inv * basis = 1 ∧ inv * (left.map φ.toRingHom - err) * basis = B + Z ∧
      (∀ x y, frequencyBox L R x ≠ frequencyBox L R y → B x y = 0) ∧
      Z.rank * R^31 ≤ (2*d+2) * Fintype.card X ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) err‖ ≤ ε ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) B‖ ≤ W := by
  obtain ⟨g,γ,hγ,hu,box⟩ := threeGridSeries (Vars := Vars) (J := J) (L := L) (m := m) (R := R)
    (H := H) (bits := bits) σ φ U e s values coords hcoords
  refine ⟨g,γ,hγ,hu,?_⟩
  intro flat perm tangent matrix x M V hVM hl hr hn hm P chart cut keep hc ht Ω η ε W f hjet hε hW hk htube hg
  refine box M V hVM hl hr hn hm (fun a => (x a : F)) P chart cut (keep := keep)
    hc ht f hjet hε hW hk htube ?_
  have hcast : φ ∘ (fun a => (x a : F)) = (fun a => (x a : ℂ)) := by
    funext a
    exact map_intCast φ (x a)
  rw [hcast]
  exact hg
#print axioms threeGridCenterJetN6
end Q484.ChartPhysical

