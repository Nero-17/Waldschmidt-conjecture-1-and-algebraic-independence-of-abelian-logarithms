import Q484.JointCrystal.Entry75SignedTranspose
import Q484.SignedOrders.RowOrders
import Q484.SignedOrders.Orders
import Q484.SignedOrders.FractionNonzero
namespace Q484.Signed
open PowerSeries Module Filter Q484.JointCrystal Q484.Crystal Q484.Height
attribute [local instance] colFintype
open scoped Topology
open scoped Matrix Classical TensorProduct

set_option maxHeartbeats 24000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
universe uD uΓ uR uSha uK uL uM
variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
local notation "MW" => (ℚ ⊗[ℤ] Wq.Point)
local notation "tors" => (Nat.card (Submodule.torsion ℤ Wq.Point))
local notation "rkMW" => (finrank ℤ Wq.Point)

theorem signedRowOrders.of_arithmetic (p : ℕ) [Fact p.Prime] (aₚ : ℤ)
    (D : Type uD) [AddCommGroup D] [Module (PowerSeries ℤ_[p]) D]
    (col : Fin 2 → D →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    {Γ : Type uΓ} {R : Type uR} {P : Type*} [Group Γ] [TopologicalSpace Γ] [AddCommGroup R]
    [DistribMulAction Γ R] [TopologicalSpace R] [IsTopologicalAddGroup R]
    [AddCommGroup P] (away : AddSubgroup (Γ → R)) (locInf : (Γ → R) → P)
    (hloc : ∀ a b, a ∈ signedCocycles Γ R → b ∈ signedCocycles Γ R →
      locInf (a + b) = locInf a + locInf b)
    (tate : D →+ P →+ AddCircle (1 : ℚ))
    (hz : ∀ m, locInf (signedCoboundary Γ R m) = 0)
    (σ : ∀ i, ↥(selmerSignedGroup away locInf tate (col i) hloc) ≃+
      ↥(selmerSignedGroup away locInf tate (col i) hloc))
    [∀ i, Module (PowerSeries ℤ_[p]) (KummerChar (selmerSignedGroup away locInf tate (col i) hloc))]
    (ξ : Fin 2 → PowerSeries ℤ_[p]) (Sha : Type uSha) [Nonempty Sha]
    (hp : 2 < p) (ha : (p : ℤ) ∣ aₚ)
    [Module (PowerSeries ℤ_[p]) (KummerChar (selmerStrictGroup away locInf hloc))]
    (perfect : Function.Surjective tate) (hr : 0 < rkMW)
    (arith : signedArithmetic Wq p aₚ D col away locInf hloc tate hz σ ξ Sha)
    (actions :
    let S := selmerStrictGroup away locInf hloc
    let B := fun i => ↥(selmerSignedGroup away locInf tate (col i) hloc)
    let N := KummerChar S
    let inc := fun i => selmerStrictInclusion away locInf hloc tate (col i)
    let loc := fun i => selmerStrictLoc away locInf hloc tate (col i) hz
    (∀ j (r : PowerSeries ℤ_[p]) (χ : KummerChar (B j)) (x : S),
      (r • χ) (inc j x) = (r • kummerPull (inc j) χ) x) ∧
    (∀ j (r : PowerSeries ℤ_[p]) (z : D),
      kummerPull (loc j) (tate (r • z)) = r • kummerPull (loc j) (tate z))) :
    signedRowOrders Wq p aₚ D col away locInf hloc tate hz σ ξ Sha hp ha perfect hr := by
  unfold signedRowOrders
  intro S B N inc loc L F₀ W _ _ _ _ _ _ _ _ _ _ _ _ s v φ hφ F K roots
  intro V Z f A h g e decomp M _ _ _ rank κ restriction surj pt closed htor lenH lenG
  intro coleman fraction Q T hs base points lifted b q H vRow htr mark α β d ι bad tamagawa logarithm
  intro hc hlog hd limit low reg ω η coord hω hF hrel hchange pair pω pη pωη pηω raw ac sprung
  have hroot := signed_root_spec K L hp ha
  have hi : AlgebraicIndependent K (Sum.elim q H) :=
    SignedMarking.independent_transpose s v vRow Q T hs b p Fact.out htr mark
  have frac := fraction_of_root_pair φ V Z h g e roots hroot.2.1 (lenH.map_ne_zero hφ) fraction
  obtain ⟨n,C₀,hinj,hker⟩ := strictKernelMatrix q
  have hw : s.equivFun ω = ![1,0] := by
    ext i
    fin_cases i <;> simp [ω,Module.Basis.equivFun_apply]
  have hη : s.equivFun η = ![0,1] := by
    ext i
    fin_cases i <;> simp [η,Module.Basis.equivFun_apply]
  have hreg : coord reg = ![coord reg 0, coord reg 1] := by
    ext i
    fin_cases i <;> rfl
  have dual := signedDualFromRelaxed away locInf hloc tate perfect col hz restriction pt closed
  unfold signedArithmetic at arith
  have out := (arith perfect hr (K:=K) φ hφ V Z f A e roots hroot.1 hroot.2.1 decomp rank κ restriction surj
    actions.1 actions.2 (fun i _ => dual i) htor lenH lenG
    (algebraMap (PowerSeries L) (FractionRing (PowerSeries L))) (IsFractionRing.injective _ _)
    coleman frac Q T hs base points lifted (b.map (Submodule.topEquiv).symm) q H hi rfl
    α β d (coord reg 0) (coord reg 1) bad tamagawa logarithm hc hlog hd limit low F ω η reg
    coord s.equivFun hω hF hrel hw hη hchange hreg pair pω pη pωη pηω raw C₀ hinj hker
    (fun hf hdet => ac hf ⟨n,C₀,hinj,hker,hdet⟩) sprung).1
  refine ⟨out.1,out.2.1,out.2.2.1,?_⟩
  intro hf
  obtain ⟨hord,h₀,h₁,hpair,hind⟩ := out.2.2.2 hf
  refine ⟨hord,h₀,h₁,?_,hind⟩
  obtain ⟨j,hj,hf',hdiv,htrans⟩ := hpair
  exact ⟨j,hj,hf',hdiv,htrans⟩

#print axioms signedRowOrders.of_arithmetic
end Q484.Signed
