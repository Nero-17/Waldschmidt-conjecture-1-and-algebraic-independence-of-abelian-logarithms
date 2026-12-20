import Q484.CrystalFull.TransportPowerKillBaseKernel
namespace Q484.Crystal
universe u
variable {O k M K C D : Type u} [CommRing O] [Field k] [Algebra O k]
    [Field M] [Field K] [Algebra O M] [Algebra k K]
    [CommRing C] [CommRing D] [Algebra O C] [Algebra k D] [Algebra O D] [IsScalarTower O k D]
set_option maxHeartbeats 2000000
theorem transport_open_chart (sur : Function.Surjective (algebraMap O k))
    (I : Ideal O) (i : C →ₐ[O] M) (j : D →ₐ[k] K)
    (p : C →ₐ[O] D) (hi : Function.Injective i) (hj : Function.Injective j)
    (hp : RingHom.ker p.toRingHom ≤ I.map (algebraMap O C))
    (R : Subalgebra O M) (ri : i.range = R)
    (x y : C) (S : Subalgebra k K) (rj : j.range = S)
    (gen : S = Algebra.adjoin k ({j (p x),j (p y)} : Set K)) :
    ∃ f : R →+* S, Function.Surjective f ∧ RingHom.ker f ≤ I.map (algebraMap O R) ∧
      ∀ (a : R) (c : C), (a:M) = i c → (f a : K) = j (p c) := by
  let u : C →ₐ[O] R := i.codRestrict R (fun a => ri ▸ (show i a ∈ i.range from ⟨a,rfl⟩))
  let v : D →ₐ[k] S := j.codRestrict S (fun a => rj ▸ (show j a ∈ j.range from ⟨a,rfl⟩))
  have bij : Function.Bijective u := by
    refine ⟨fun a b h => hi (congrArg Subtype.val h), ?_⟩
    intro a
    obtain ⟨c,hc⟩ : (a:M) ∈ i.range := ri.symm ▸ a.property
    exact ⟨c,Subtype.ext hc⟩
  let e := AlgEquiv.ofBijective u bij
  let f : R →+* S := v.toRingHom.comp (p.toRingHom.comp e.symm.toRingEquiv.toRingHom)
  have eq (a : C) : (f (u a) : K) = j (p a) := by
    change j (p (e.symm (e a))) = _
    rw [e.symm_apply_apply]
  refine ⟨f,?_,?_,?_⟩
  · have all (z : K) (hz : z ∈ Algebra.adjoin k ({j (p x),j (p y)} : Set K)) :
        ∃ a : R, (f a : K) = z := by
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
      · intro w hw
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl
        · exact ⟨u x,eq x⟩
        · exact ⟨u y,eq y⟩
      · intro r
        obtain ⟨a,rfl⟩ := sur r
        refine ⟨u (algebraMap O C a),?_⟩
        rw [eq,p.commutes,IsScalarTower.algebraMap_apply O k D,j.commutes]
      · rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
        exact ⟨a+b,by rw [map_add]; rfl⟩
      · rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
        exact ⟨a*b,by rw [map_mul]; rfl⟩
    intro z
    obtain ⟨a,ha⟩ := all z (gen ▸ z.property)
    exact ⟨a,Subtype.ext ha⟩
  · intro a ha
    obtain ⟨c,rfl⟩ := bij.2 a
    have hc : p c = 0 := hj (by rw [← eq, RingHom.mem_ker.mp ha,map_zero]; rfl)
    have hl : I.map (algebraMap O C) ≤ (I.map (algebraMap O R)).comap u.toRingHom := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro a h
      change u (algebraMap O C a) ∈ I.map (algebraMap O R)
      rw [u.commutes]
      exact Ideal.mem_map_of_mem _ h
    exact hl (hp hc)
  · intro a c h
    rw [show a = u c from Subtype.ext h,eq]
end Q484.Crystal

