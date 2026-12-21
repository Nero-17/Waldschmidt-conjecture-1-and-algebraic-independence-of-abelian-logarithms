import Q484.CrystalFull.TransportLiftSquareBall
namespace Q484.Crystal
variable {B S k : Type*} [CommRing B] [CommRing S] [CommRing k]
set_option maxHeartbeats 900000

theorem transport_level_projection (B : Type*) [CommRing B] (p n : ℕ) :
    let J := Ideal.span {(p:B)}
    let R := B ⧸ J^(n+1)
    let T := B ⧸ J
    ∃ i : Algebra R T, letI := i
      IsScalarTower B R T ∧
      (∀ x, algebraMap R T (Ideal.Quotient.mk (J^(n+1)) x) = Ideal.Quotient.mk J x) ∧
      Function.Surjective (algebraMap R T) ∧
      RingHom.ker (algebraMap R T) = Ideal.span {(p:R)} ∧
      (∀ z, algebraMap R T z = 0 → IsNilpotent z) ∧ (p:R)^(n+1) = 0 := by
  intro J R T
  let f : R →+* T := Ideal.Quotient.lift (J^(n+1)) (Ideal.Quotient.mk J)
    (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_le_self (Nat.succ_ne_zero n) h))
  letI := f.toAlgebra
  have hc (x : B) : algebraMap R T (Ideal.Quotient.mk (J^(n+1)) x) =
      Ideal.Quotient.mk J x := rfl
  have ker : RingHom.ker (algebraMap R T) = Ideal.span {(p:R)} := by
    apply le_antisymm
    · intro z hz
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [RingHom.mem_ker,hc,Ideal.Quotient.eq_zero_iff_mem] at hz
      obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hz
      rw [Ideal.mem_span_singleton,ha,map_mul,map_natCast]
      exact dvd_mul_right _ _
    · apply Ideal.span_le.mpr
      apply Set.singleton_subset_iff.mpr
      change algebraMap R T (p:R) = 0
      rw [← map_natCast (Ideal.Quotient.mk (J^(n+1))),hc,Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
  have hp : (p:R)^(n+1) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (J^(n+1))),← map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) _
  refine ⟨inferInstance,IsScalarTower.of_algebraMap_eq (fun _ => rfl),hc,?_,ker,?_,hp⟩
  · intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨_,hc y⟩
  · intro z hz
    have h : z ∈ RingHom.ker (algebraMap R T) := hz
    rw [ker,Ideal.mem_span_singleton] at h
    obtain ⟨a,rfl⟩ := h
    exact ⟨n+1,by rw [mul_pow,hp,zero_mul]⟩

theorem transport_level_residue (p : ℕ) (ι : S →+* B) (δ : S →+* k)
    (sur : Function.Surjective δ) (ker : RingHom.ker δ = Ideal.span {(p:S)}) :
    let J := Ideal.span {(p:B)}
    ∃ i : Algebra k (B ⧸ J), letI := i
      ∀ z, algebraMap k (B ⧸ J) (δ z) = Ideal.Quotient.mk J (ι z) := by
  intro J
  let q := (Ideal.Quotient.mk J).comp ι
  have le : RingHom.ker δ ≤ RingHom.ker q := by
    rw [ker]
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    change Ideal.Quotient.mk J (ι (p:S)) = 0
    rw [map_natCast,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  let e := RingHom.quotientKerEquivOfSurjective sur
  let g := Ideal.Quotient.lift (RingHom.ker δ) q le
  let j := g.comp e.symm.toRingHom
  refine ⟨j.toAlgebra,fun z => ?_⟩
  change g (e.symm (e (Ideal.Quotient.mk (RingHom.ker δ) z))) = _
  rw [e.symm_apply_apply]
  rfl
#print axioms transport_level_projection
#print axioms transport_level_residue
end Q484.Crystal
