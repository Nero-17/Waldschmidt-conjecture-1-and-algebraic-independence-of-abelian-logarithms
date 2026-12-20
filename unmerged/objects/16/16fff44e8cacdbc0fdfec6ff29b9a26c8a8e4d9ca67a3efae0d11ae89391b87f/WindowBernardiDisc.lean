import Q484.HeightFull.BernardiSigma
import Q484.SingleCrystal.BernardiMarks
import Q484.Signed.BernardiUniformMultiple
namespace Q484.JointCrystal
open Q484.Height Q484.Signed Q484.Mixed Filter Topology PowerSeries
set_option maxHeartbeats 1600000

variable {G M K : Type} [AddCommGroup G] [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M]

theorem window_disc_multiple [Field K] [CharZero K] (loc : G →+ M)
    (b h : G → K) (hh : BernardiNormalized b h)
    (P : G → Prop) (near : ∀ᶠ A in comap loc (𝓝 0), A ≠ 0 → P A) :
    ∃ (n : ℕ) (disc : AddSubgroup G), 0 < n ∧
      (∀ m : ℕ, n ∣ m → ∀ A : G, m • A ∈ disc) ∧
      (∀ x y : disc, b ↑(x+y) + b ↑(x-y) = 2*b ↑x + 2*b ↑y) ∧
      (∀ x ∈ disc, x ≠ 0 → P x) := by
  obtain ⟨n,hn,all⟩ := bernardi_uniform_multiple loc b h hh P near
  let f : G →+ G := n • AddMonoidHom.id G
  have hf (x : G) : f x = n • x := rfl
  have eq (x : f.range) : b x = h x := by
    obtain ⟨a,ha⟩ := x.property
    rw [← ha,hf,bernardi_quad_nsmul h hh.1]
    exact (all n dvd_rfl a).1
  refine ⟨n,f.range,hn,?_,?_,?_⟩
  · rintro m ⟨k,rfl⟩ A
    exact ⟨k • A, (hf _).trans (mul_smul n k A).symm⟩
  · intro x y
    rw [eq,eq,eq,eq]
    exact hh.1 x y
  · rintro x ⟨a,rfl⟩
    exact (all n dvd_rfl a).2

#print axioms window_disc_multiple
end Q484.JointCrystal

