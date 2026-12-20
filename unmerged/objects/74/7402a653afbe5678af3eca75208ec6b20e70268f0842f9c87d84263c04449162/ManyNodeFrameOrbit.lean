import Q484.JointCrystal.ManyNodeFrameGalois
import Q484.JointCrystal.ManyNodeCenterTranslate
import Q484.HeightFull.OrbitGridUnit
namespace Q484.JointCrystal
open Q484.Height.ComplexFactor Q484.Height Q484.Height.MarkedProjection Q484.FourierCut Q484.Crystal Q484.Upper
open scoped Classical
set_option maxHeartbeats 3300000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {I E B F L : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup B]
    [Field L] [Field F] [Algebra L F] [DistribMulAction (F ≃ₐ[L] F) E]
    [DistribMulAction (F ≃ₐ[L] F) B] {N : ℕ} [NeZero N]
    (P₀ Q : E) (hQ : N • Q = P₀) (fixed : ∀ g : F ≃ₐ[L] F, g • P₀ = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β : killedBy N B ≃+ ZMod N × ZMod N)
    {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
local notation "G" => (Fin d → ZMod N)
local notation "Lab" => Labels (upperMarks (I := I))

theorem manyNodeFrameOrbit (τ : F →+* ℂ) (g : F ≃ₐ[L] F)
    (base : E → I → B) (mark : ∀ i, upperMarks i → B)
    (coords : ZMod N → E → (Bool → Fin 2 → B) → Values (F := F) Lab)
    (hq : ∀ (g : F ≃ₐ[L] F) z i, g • base z i = base (g • z) i)
    (hd : ∀ (g : F ≃ₐ[L] F) i j, g • mark i j = mark i j)
    (haction : ∀ (g : F ≃ₐ[L] F) r z Y, Good (base z) mark → (∀ s i, Y s i ≠ 0) →
      MarkedProjection.transport g (coords r z Y) = coords r (g • z) (fun s i => g • Y s i))
    (Z : FrameForms Lab d) (E₀ : EllipticChart Lab) :
    let rows := fun x : G => hpOrbitInput Q basis β idx (.ofAdd x)
    let ok := fun x => Good (combined (base (rows x).2.1) (rows x).2.2) (marks mark)
    let v := fun x => coords (rows x).1 (rows x).2.1 (rows x).2.2
    let act := columnProduct (columnLinear N P₀ Q hQ fixed basis) (pureRepresentation N β)
    let M := curveBoxMatrix idx act g
    let perm := (curveBoxTransport M.val M.isUnit).toEquiv
    let grid := fun x => Q484.FourierCut.gridPoint (torsionEquiv d N x)
    (∀ x, ok x → GridValues τ (v x) Z E₀ (fun j => (grid x j : ℂ))) →
    ∀ x, ok x → GridValues (τ.comp g.toRingEquiv.toRingHom) (v x) Z E₀
      (fun j => (grid (perm x) j : ℂ)) := by
  intro rows ok v act M perm grid hval
  refine manyNodeFrameGalois τ g ok v perm Z E₀ grid ?_ hval
  intro x t
  have hh := orbitProjectiveGrid_map P₀ Q hQ fixed basis β idx 1 (projection base mark coords)
    (projection_galois base mark coords hq hd haction) g (.ofAdd x) t
  have he : orbitGridPerm idx (act g) (.ofAdd x) = .ofAdd (perm x) := by
    have h := curveBoxTransport_col idx act g (x ∘ idx.symm)
    rw [show (x ∘ idx.symm) ∘ idx = x from funext fun j => congrArg x (idx.symm_apply_apply j)] at h
    exact congrArg Multiplicative.ofAdd h.symm
  change ∃ c : Fˣ, ∀ j, g (orbitProjectiveGrid Q basis β idx 1 (projection base mark coords)
    (.ofAdd x) t j) = (c:F) * orbitProjectiveGrid Q basis β idx 1 (projection base mark coords)
      (orbitGridPerm idx (act g) (.ofAdd x)) t j at hh
  rw [he] at hh
  simp only [orbitProjectiveGrid, one_smul] at hh
  exact hh
#print axioms manyNodeFrameOrbit
end Q484.JointCrystal
