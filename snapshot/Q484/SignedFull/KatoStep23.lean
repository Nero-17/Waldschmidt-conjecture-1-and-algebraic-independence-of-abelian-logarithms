import Q484.SignedFull.KatoHSquare23
import Q484.SignedFull.KatoAdjacent23

namespace Q484.Signed
variable {G D Δ B M : Type*} [Group G] [Group D] [Group Δ] [Group B]
    (π : G →* Δ) (ρ : G →* B) (π' : D →* Δ)
    (e : ρ.ker ≃* D) (he : ∀ x : ρ.ker, π' (e x) = π x)

def katoUpper23 : (ρ.comp π.ker.subtype).ker →* π'.ker where
  toFun n := ⟨e ⟨n.val,n.property⟩, by
    rw [MonoidHom.mem_ker, he]
    exact n.val.property⟩
  map_one' := Subtype.ext (map_one e)
  map_mul' x y := Subtype.ext (map_mul e ⟨x.val,x.property⟩ ⟨y.val,y.property⟩)

set_option maxHeartbeats 1200000 in
theorem katoStep23 [Fintype B] [AddCommGroup M] [DistribMulAction G M]
    [DistribMulAction D M] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace D] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousSMul G M] [TopologicalSpace B] [DiscreteTopology B]
    (hρ : Continuous ρ) (ce : Continuous e) (act : ∀ x (m : M), e x • m = (x : G) • m)
    (t : B → π.ker) (ht : ∀ y, ρ (t y) = y) :
    ∃ (d : katoHOne22 D M →+ katoHOne22 G M)
      (u : katoHOne22 π'.ker M →+ katoHOne22 π.ker M),
      (∀ a (f : D → M), a.val = QuotientAddGroup.mk f →
        (d a).val = QuotientAddGroup.mk
          (katoTransfer22 ρ (fun y => (t y : G)) ht (fun x => f (e x)))) ∧
      (∀ a (f : π'.ker → M), a.val = QuotientAddGroup.mk f →
        (u a).val = QuotientAddGroup.mk (katoTransfer22 (ρ.comp π.ker.subtype) t ht
          (fun x => f (katoUpper23 π ρ π' e he x)))) := by
  have cu : Continuous (katoUpper23 π ρ π' e he) :=
    (ce.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _
  obtain ⟨l,hl⟩ := katoPull23 (M := M) e.toMonoidHom ce act
  obtain ⟨L,hL⟩ := katoPull23 (M := M) (katoUpper23 π ρ π' e he) cu
    (fun x m => act ⟨x.val,x.property⟩ m)
  obtain ⟨_,d,_,_,hd,_⟩ := katoHTraceStrong23 (M := M) ρ (fun y => (t y : G)) ht hρ
  obtain ⟨_,u,_,_,hu,_⟩ := katoHTraceStrong23 (M := M) (ρ.comp π.ker.subtype) t ht
    (hρ.comp continuous_subtype_val)
  exact ⟨d.comp l,u.comp L,fun a f h => hd _ _ (hl a f h),fun a f h => hu _ _ (hL a f h)⟩

#print axioms katoStep23
end Q484.Signed
