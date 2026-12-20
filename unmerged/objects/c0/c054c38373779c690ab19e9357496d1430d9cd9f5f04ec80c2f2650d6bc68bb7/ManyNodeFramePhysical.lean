import Q484.HeightComplex.MarkedPhysicalGalois
import Q484.JointCrystal.ManyNodeFrameOrbit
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

theorem manyNodeFramePhysical [DecidableEq F] (W : WeierstrassCurve.Affine L) (τ : F →+* ℂ) (g : F ≃ₐ[L] F)
    (base : E → I → B) (mark : ∀ i, upperMarks i → B)
    (φ : B → WeierstrassCurve.Affine.Point (W.baseChange F))
    (vec : ZMod N → E → (Bool → Fin 2 → B) → I ⊕ (Bool × Fin 2) → F)
    (tor : ZMod N → E → (Bool → Fin 2 → B) → ∀ i, Lab i → F)
    (hq : ∀ (g : F ≃ₐ[L] F) z i, g • base z i = base (g • z) i)
    (hd : ∀ (g : F ≃ₐ[L] F) i j, g • mark i j = mark i j)
    (he : ∀ (g : F ≃ₐ[L] F) y, φ (g • y) = WeierstrassCurve.Affine.Point.map
      (W' := W) g.toAlgHom (φ y))
    (hb : ∀ (g : F ≃ₐ[L] F) r z Y, Good (base z) mark → (∀ s i, Y s i ≠ 0) →
      ∀ i, g (vec r z Y i) = vec r (g • z) (fun s i => g • Y s i) i)
    (hc : ∀ (g : F ≃ₐ[L] F) r z Y, Good (base z) mark → (∀ s i, Y s i ≠ 0) →
      ∀ i j, g (tor r z Y i j) = tor r (g • z) (fun s i => g • Y s i) i j)
    (Z : FrameForms Lab d) (E₀ : EllipticChart Lab) :
    let coords := gridPhysicalFamily W base mark φ ZMod.val N vec tor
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
  refine manyNodeFrameOrbit P₀ Q hQ fixed basis β idx τ g base mark
    (gridPhysicalFamily W base mark φ ZMod.val N vec tor) hq hd ?_ Z E₀
  intro σ a x y h h'
  unfold gridPhysicalFamily
  refine gridPhysical_transport W σ _ _ _ _ _ _ _ _ _ ?_ ?_ (hb σ a x y h h') (hc σ a x y h h')
  · intro i
    rw [← he]
    cases i with
    | inl i => exact congrArg φ (hq σ x i).symm
    | inr i => rfl
  · intro i j
    rw [← he]
    cases i with
    | inl i => exact congrArg φ (hd σ i j)
    | inr i => exact Empty.elim j
#print axioms manyNodeFramePhysical
end Q484.JointCrystal
