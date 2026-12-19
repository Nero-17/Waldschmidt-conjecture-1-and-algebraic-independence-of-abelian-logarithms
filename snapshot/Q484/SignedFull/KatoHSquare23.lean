import Q484.SignedFull.KatoTowerProduct22
import Q484.SignedFull.KatoHTraceStrong23

namespace Q484.Signed

theorem katoPull23 {G H M : Type*} [Group G] [Group H] [AddCommGroup M]
    [DistribMulAction G M] [DistribMulAction H M] [TopologicalSpace G]
    [TopologicalSpace H] [TopologicalSpace M] [IsTopologicalAddGroup M]
    (i : H →* G) (hi : Continuous i) (act : ∀ h (m : M), i h • m = h • m) :
    ∃ r : katoHOne22 G M →+ katoHOne22 H M,
      ∀ a (f : G → M), a.val = QuotientAddGroup.mk f →
        (r a).val = QuotientAddGroup.mk (fun h => f (i h)) := by
  let p : (G → M) →+ (H → M) :=
    { toFun := fun f h => f (i h)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let R := QuotientAddGroup.map (signedCoboundary G M).range
    (signedCoboundary H M).range p (by
      rintro _ ⟨m, rfl⟩
      refine ⟨m, ?_⟩
      funext h
      change h • m - m = i h • m - m
      rw [act])
  have hr (a : katoHOne22 G M) : R a.val ∈ katoHOne22 H M := by
    obtain ⟨f, hf, he⟩ := a.property
    rw [← he]
    refine ⟨p f, ⟨hf.1.comp hi, ?_⟩, rfl⟩
    intro x y
    change f (i (x*y)) = f (i x) + x • f (i y)
    rw [map_mul, hf.2, act]
  refine ⟨(R.comp (katoHOne22 G M).subtype).codRestrict _ hr, ?_⟩
  intro a f he
  change R a.val = _
  rw [he]
  rfl

set_option maxHeartbeats 1200000 in
theorem katoHSquare23 {G Δ B M : Type*} [Group G] [Group Δ] [Group B]
    [Fintype Δ] [Fintype B] [AddCommGroup M] [DistribMulAction G M]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousSMul G M]
    [TopologicalSpace Δ] [DiscreteTopology Δ] [TopologicalSpace B] [DiscreteTopology B]
    (π : G →* Δ) (ρ : G →* B) (hπ : Continuous π) (hρ : Continuous ρ)
    (s : Δ → ρ.ker) (hs : ∀ x, π (s x) = x)
    (t : B → π.ker) (ht : ∀ y, ρ (t y) = y) :
    ∃ (c : katoHOne22 π.ker M →+ katoHOne22 G M)
      (d : katoHOne22 ρ.ker M →+ katoHOne22 G M)
      (l : katoHOne22 (π.prod ρ).ker M →+ katoHOne22 π.ker M)
      (r : katoHOne22 (π.prod ρ).ker M →+ katoHOne22 ρ.ker M),
      (∀ a (f : (π.prod ρ).ker → M), a.val = QuotientAddGroup.mk f →
        (c (l a)).val = QuotientAddGroup.mk
          (katoTransfer22 π (fun x => (s x : G)) hs
            (katoTransfer22 (ρ.comp π.ker.subtype) t ht (fun u => f (katoNested22 π ρ u)))) ∧
        (d (r a)).val = QuotientAddGroup.mk
          (katoTransfer22 ρ (fun y => (t y : G)) ht
            (katoTransfer22 (π.comp ρ.ker.subtype) s hs
              (fun u => f (katoSwap22 π ρ (katoNested22 ρ π u)))))) ∧
      ∀ a, c (l a) = d (r a) := by
  let i : (ρ.comp π.ker.subtype).ker →* (π.prod ρ).ker :=
    { toFun := katoNested22 π ρ
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let j : (π.comp ρ.ker.subtype).ker →* (π.prod ρ).ker :=
    { toFun := fun u => katoSwap22 π ρ (katoNested22 ρ π u)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  obtain ⟨u,hu⟩ := katoPull23 (M := M) i
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) (fun _ _ => rfl)
  obtain ⟨v,hv⟩ := katoPull23 (M := M) j
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) (fun _ _ => rfl)
  obtain ⟨_,c,_,_,hc,_⟩ := katoHTraceStrong23 (M := M) π (fun x => (s x : G)) hs hπ
  obtain ⟨_,d,_,_,hd,_⟩ := katoHTraceStrong23 (M := M) ρ (fun y => (t y : G)) ht hρ
  obtain ⟨_,l,_,_,hl,_⟩ := katoHTraceStrong23 (M := M) (ρ.comp π.ker.subtype) t ht
    (hρ.comp continuous_subtype_val)
  obtain ⟨_,r,_,_,hr,_⟩ := katoHTraceStrong23 (M := M) (π.comp ρ.ker.subtype) s hs
    (hπ.comp continuous_subtype_val)
  refine ⟨c,d,l.comp u,r.comp v, ?_, ?_⟩
  · intro a f he
    exact ⟨hc _ _ (hl _ _ (hu a f he)), hd _ _ (hr _ _ (hv a f he))⟩
  · intro a
    obtain ⟨f,hf,he⟩ := a.property
    obtain ⟨a₁,a₂,h₁,h₂,h⟩ := katoReps22 (M := M) π ρ s hs t ht
    apply Subtype.ext
    refine (hc _ _ (hl _ _ (hu a f he.symm))).trans
      (Eq.trans ?_ (hd _ _ (hr _ _ (hv a f he.symm))).symm)
    let q := QuotientAddGroup.mk' (signedCoboundary G M).range
    exact (congrArg q (h f).1).trans
      ((QuotientAddGroup.eq_iff_sub_mem.mpr
        (katoSection22 (π.prod ρ) a₂ a₁ h₂ h₁ f hf.2)).trans (congrArg q (h f).2).symm)

#print axioms katoHSquare23
end Q484.Signed
