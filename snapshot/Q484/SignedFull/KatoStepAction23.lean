import Q484.SignedFull.KatoStep23
import Q484.SignedFull.KatoHAction22
import Q484.SignedFull.KatoResAction23

namespace Q484.Signed

variable {G G' Δ B M : Type*} [Group G] [Group G'] [Group Δ] [Group B] [Fintype B]
    [AddCommGroup M] [DistribMulAction G M] [DistribMulAction G' M]
    [TopologicalSpace G] [TopologicalSpace G'] [TopologicalSpace M] [IsTopologicalAddGroup M]
    (π : G →* Δ) (ρ : G →* B) (π' : G' →* Δ) (e : ρ.ker ≃* G')
    (he : ∀ x : ρ.ker, π' (e x) = π x)
    (t : B → π.ker) (ht : ∀ y, ρ (t y) = y)
    (up : katoHOne22 π'.ker M →+ katoHOne22 π.ker M)
    (hu : ∀ (a : katoHOne22 π'.ker M) (f : π'.ker → M), a.val = QuotientAddGroup.mk f →
      (up a).val = QuotientAddGroup.mk (katoTransfer22 (ρ.comp π.ker.subtype) t ht
        (fun v => f (katoUpper23 π ρ π' e he v))))

include hu in
theorem katoStepRes23
    (down : katoHOne22 G' M →+ katoHOne22 G M)
    (hd : ∀ (a : katoHOne22 G' M) (f : G' → M), a.val = QuotientAddGroup.mk f →
      (down a).val = QuotientAddGroup.mk (katoTransfer22 ρ (fun y => (t y : G)) ht
        (fun v => f (e v))))
    (r : katoHOne22 G M →+ katoHOne22 π.ker M)
    (r' : katoHOne22 G' M →+ katoHOne22 π'.ker M)
    (hr : ∀ (a : katoHOne22 G M) (f : G → M), a.val = QuotientAddGroup.mk f →
      (r a).val = QuotientAddGroup.mk (fun n : π.ker => f n))
    (hr' : ∀ (a : katoHOne22 G' M) (f : G' → M), a.val = QuotientAddGroup.mk f →
      (r' a).val = QuotientAddGroup.mk (fun n : π'.ker => f n))
    (a : katoHOne22 G' M) : r (down a) = up (r' a) := by
  obtain ⟨f,_,hf⟩ := a.property
  apply Subtype.ext
  rw [hr _ _ (hd a f hf.symm), hu _ _ (hr' a f hf.symm)]
  exact congrArg QuotientAddGroup.mk (funext (katoResStep23 π ρ t ht (fun v => f (e v))))

set_option maxHeartbeats 1800000 in
include hu in
theorem katoStepAction23 [ContinuousSMul G M]
    (sm : ∀ (u : ρ.ker) (m : M), e u • m = (u : G) • m)
    (s : Δ → G) (s' : Δ → G') (hs : ∀ x, π (s x) = x) (hs' : ∀ x, π' (s' x) = x)
    (a : Δ → katoHOne22 π.ker M →+ katoHOne22 π.ker M)
    (a' : Δ → katoHOne22 π'.ker M →+ katoHOne22 π'.ker M)
    (ha : ∀ x (b : katoHOne22 π.ker M) (f : π.ker → M), b.val = QuotientAddGroup.mk f →
      (a x b).val = QuotientAddGroup.mk (katoConjCochain22 π (s x) f))
    (ha' : ∀ x (b : katoHOne22 π'.ker M) (f : π'.ker → M), b.val = QuotientAddGroup.mk f →
      (a' x b).val = QuotientAddGroup.mk (katoConjCochain22 π' (s' x) f))
    (x : Δ) (b : katoHOne22 π'.ker M) : a x (up b) = up (a' x b) := by
  obtain ⟨f,hf,hb⟩ := b.property
  let u := e.symm (s' x)
  have eu : e u = s' x := e.apply_symm_apply _
  have hπ : π u = x := by rw [← he, eu, hs']
  let k : π.ker := ⟨(s x)⁻¹ * u, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hs, hπ, inv_mul_cancel]⟩
  have hk : s x * (k : G) = u := mul_inv_cancel_left _ _
  let F := fun v => f (katoUpper23 π ρ π' e he v)
  let T := katoTransfer22 (ρ.comp π.ker.subtype) t ht F
  have heq : (up b).val = QuotientAddGroup.mk T := hu b f hb.symm
  have hT : T ∈ signedCocycles π.ker M :=
    (signed_mk_mem_map_iff _ (signedCoboundary_le_cocycles π.ker M) T).mp
      (heq ▸ (up b).property)
  have inner : (up b).val = QuotientAddGroup.mk (katoConjCochain22 π k T) := by
    rw [heq]
    symm
    exact QuotientAddGroup.eq_iff_sub_mem.mpr ⟨_, (katoInner22 π k T hT.2).symm⟩
  have hF (v w : (ρ.comp π.ker.subtype).ker) : F (v*w) = F v + v.val • F w := by
    unfold F
    rw [map_mul, hf.2]
    exact congrArg (_ + ·) (sm ⟨v.val, v.property⟩ _)
  apply Subtype.ext
  rw [ha x _ _ inner, ← katoConjMul22, hk, hu _ _ (ha' x b f hb.symm)]
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  have step := katoActionStep23 π ρ t ht u F hF
  rw [← eu]
  convert step using 3
  funext n
  change e u • f (katoConjArg22 π' (e u) (katoUpper23 π ρ π' e he n)) = _
  rw [sm]
  apply congrArg (fun z : M => (u : G) • z)
  apply congrArg f
  apply Subtype.ext
  change (e u)⁻¹ * e ⟨n.val,n.property⟩ * e u = e _
  rw [← map_inv, ← map_mul, ← map_mul]
  apply congrArg e
  exact Subtype.ext rfl

#print axioms katoStepRes23
#print axioms katoStepAction23
end Q484.Signed
