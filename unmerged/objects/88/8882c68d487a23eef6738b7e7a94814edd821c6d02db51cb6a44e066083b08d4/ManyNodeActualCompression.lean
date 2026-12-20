import Q484.JointCrystal.ManyNodeCompression
import Q484.JointCrystal.ManyNodeEvent

noncomputable section
namespace Q484.JointCrystal
open scoped Classical Kronecker
open Q484.Tensor Q484.Compression Q484.CrystalFull Q484.General Q484.Main Q484.Stopping Q484.Upper
variable {σ J L P η G : Type} [Fintype σ] [DecidableEq σ] [Fintype J] [DecidableEq J]
    [Fintype P] [DecidableEq P] [Fintype L] [Group G]
    {N h aux : ℕ} [NeZero N] (e : Words σ h) (pool : Finset ℕ)
    [inst : ∀ p : ↥pool, Fact p.val.Prime]
    (hqN : aux ∣ N) (hdv : ∀ p : ↥pool, p.val ∣ N)
    (eqns : Set (Words σ h → ℤ))
    (comp : ∀ p : ↥pool, Submodule (ZMod p.val) (Words σ h → ZMod p.val))
    (hc : ∀ p : ↥pool, IsCompl (reducedEquationLattice p.val eqns) (comp p))
    (Z : ∀ p : ↥pool, comp p →ₗ[ZMod p.val] reducedEquationLattice p.val eqns)
    (act : G →* CoordinateAut (Words σ h) N) (g : G)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1000000

def manyCompressionBound {ι : Type} [DecidableEq ι] [Fintype ι]
    (H : AddSubgroup (ι → ZMod N)) [Fintype H]
    (q : ι → ℕ) (hq : ∀ i, 0 < q i) [∀ i, NeZero (N * q i)] : Prop :=

theorem manyCompressionBound_proof {ι : Type} [DecidableEq ι] [Fintype ι]
    (H : AddSubgroup (ι → ZMod N)) [Fintype H]
    (q : ι → ℕ) (hq : ∀ i, 0 < q i) [∀ i, NeZero (N * q i)] :
    manyCompressionBound (J:=J) (L:=L) (P:=P) (η:=η) H q hq := by
  unfold manyCompressionBound
  intro m hsize hm base z L₀ ε hL hε hbnd hgap δ c indices Q n
  intro X V I A v r cost M Y fee
  exact manyNodeCompression H q hq hsize hm base z L₀ ε hL hε hbnd hgap δ c indices Q fee n
    (fun l => Finset.le_sup (f := cost) (Finset.mem_univ l))

theorem manyNodeActualCompression
    (q : Words σ h → ℕ) (hq : ∀ i, 0 < q i) [∀ i, NeZero (N * q i)] :
    let S := samplingSubgroup e pool hqN hdv (fun p => pulledGraph (hc p) (Z p))
    let H := S.map (act g).toAddEquiv.toAddMonoidHom
    manyCompressionBound (J:=J) (L:=L) (P:=P) (η:=η) H q hq := by
  intro S H
  exact manyCompressionBound_proof H q hq

end Q484.JointCrystal
