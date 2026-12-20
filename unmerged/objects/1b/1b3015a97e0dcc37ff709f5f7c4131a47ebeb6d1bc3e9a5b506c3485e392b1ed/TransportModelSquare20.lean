import Q484.CrystalFull.TransportModelEdge20
import Q484.CrystalFull.TransportModelSplit20
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential TrivSqZeroExt
universe u
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency true
variable {R D C M : Type u} [CommRing R] [CommRing D] [CommRing C] [Algebra R D] [Algebra R C]
  {J : Ideal D} {N : ℕ}
def pdEdgeRead20 (e : DividedPowers J) (a b : C →ₐ[R] D) (pos : 0 < N) (c : C) (ω : Ω[C⁄R])
    (t : D) : Prop :=
  ∀ (U : Type u) [CommRing U] [Algebra R U] (K : Ideal U)
    (d : DividedPowers K) (hs : (N : U) = 0) (F : D →ₐ[R] U), e.IsDPMorphism d F.toRingHom →
    ∀ (L : Type u) (Q : TracePathAtlas R U C K N L) (i j : L),
      F.comp a = Q.f i → F.comp b = Q.f j → F t = Q.f i c - Q.integral d pos hs i j ω

theorem pdEdgeSquare20 (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    [Algebra W.CoordinateRing C] [IsScalarTower R W.CoordinateRing C]
    [IsLocalization.Away (AdjoinRoot.root W.polynomial) C]
    (e : DividedPowers J) (a b : C →ₐ[R] D) (ab : ∀ x, a x - b x ∈ J)
    (pos : 0 < N) (hN : (N : D) = 0) (c : C) (ω : Ω[C⁄R]) (t : D)
    (ht : pdEdgeRead20 e a b pos c ω t)
    [AddCommGroup M] [Module R M] [Module D M] [Module Dᵐᵒᵖ M] [IsCentralScalar D M]
    [IsScalarTower R D M] [IsScalarTower R Dᵐᵒᵖ M]
    (δ : Derivation R D M) (hd : ∀ x ∈ J, ∀ n : ℕ, δ (e.dpow (n+1) x) = e.dpow n x • δ x) :
    δ t = δ (a c) + δ.liftKaehlerDifferential (freeFormPull a ω) -
      δ.liftKaehlerDifferential (freeFormPull b ω) := by
  let f := traceGraphAlg (0 : Derivation R D M)
  let p := traceGraphAlg δ
  have hs : (N : TrivSqZeroExt D M) = 0 := by
    simpa only [map_natCast,map_zero] using congrArg p hN
  let L := {q : C →ₐ[R] TrivSqZeroExt D M // ∀ x, (q x).fst - a x ∈ J}
  let i : L := ⟨f.comp a,fun x => by change a x - a x ∈ J; rw [sub_self]; exact J.zero_mem⟩
  let j : L := ⟨f.comp b,fun x => by change b x - a x ∈ J; simpa only [neg_sub] using J.neg_mem (ab x)⟩
  let k : L := ⟨p.comp a,fun x => by change a x - a x ∈ J; rw [sub_self]; exact J.zero_mem⟩
  let l : L := ⟨p.comp b,fun x => by change b x - a x ∈ J; simpa only [neg_sub] using J.neg_mem (ab x)⟩
  have diff (u v : L) (x : C) : u.val x - v.val x ∈ splitIdeal J M := by
    change (u.val x).fst - (v.val x).fst ∈ J
    simpa only [sub_sub_sub_cancel_right] using J.sub_mem (u.property x) (v.property x)
  obtain ⟨Q,hQ⟩ := trace_path_local_atlas W C (splitPD e M) pos hs (fun u : L => u.val) diff
  have hi : Q.f i = f.comp a := by rw [hQ] <;> rfl
  have hj : Q.f j = f.comp b := by rw [hQ] <;> rfl
  have hk : Q.f k = p.comp a := by rw [hQ] <;> rfl
  have hl : Q.f l = p.comp b := by rw [hQ] <;> rfl
  obtain ⟨hf,hp,_⟩ := splitGraph_compare e δ hd
  have bot := ht _ _ (splitPD e M) hs f hf _ Q i j hi.symm hj.symm
  have top := ht _ _ (splitPD e M) hs p hp _ Q k l hk.symm hl.symm
  rw [hi,AlgHom.comp_apply] at bot
  rw [hk,AlgHom.comp_apply] at top
  have sq := (Q.integral_triangle (splitPD e M) pos hs i k l).symm.trans
    (Q.integral_triangle (splitPD e M) pos hs i j l)
  have h := congrArg TrivSqZeroExt.snd (DFunLike.congr_fun sq ω)
  rw [LinearMap.add_apply,LinearMap.add_apply,snd_add,snd_add,
    modelSplitForm20 W e δ Q pos hs i k a hi hk ω,
    modelSplitForm20 W e δ Q pos hs j l b hj hl ω] at h
  have hbot := congrArg TrivSqZeroExt.snd bot
  have htop := congrArg TrivSqZeroExt.snd top
  rw [snd_sub] at hbot htop
  change (0 : M) = 0 - _ at hbot
  change δ t = δ (a c) - _ at htop
  have hb := sub_eq_zero.mp hbot.symm
  rw [← hb,zero_add] at h
  rw [htop,← h]
  abel
#print axioms pdEdgeSquare20
end Q484.CrystalFull

