import Q484.HeightFull.RankArchGeneratedLift
import Q484.HeightFull.VectorDiskLabel
namespace Q484.Height
open Q484.HeightDisk
variable {G B E V : Type} [AddCommGroup G] [AddCommGroup B] [AddCommGroup E]
  [AddCommGroup V] [Module ℚ V]

theorem rankArchGeneratedVector (N : ℕ) (pos : 0 < N) (π : G →+ B) (Q R : G)
    (hQ : N • Q = R) (free : ∀ k : ℤ, k • π R = 0 → k = 0)
    (p : E →+ B) (surj : Function.Surjective p) (ker : p.ker ≃+ V)
    (Y : E) (hy : p Y = π R) :
    let U := AddSubgroup.zmultiples Q ⊔ killedBy N G
    ∃ h : U →+ E, (∀ x, p (h x) = π x.val) ∧
      (∀ x : U, x.val = R → h x = Y) ∧
      (∀ x : U, ∃ k : ℤ, N • h x = k • Y ∧ N • x.val = k • R) ∧
      (∀ x : U, N • x = 0 → π x.val = 0 → h x = 0) := by
  intro U
  obtain ⟨y,ey⟩ := surj (π Q)
  have hd : Y - N • y ∈ p.ker := by
    rw [AddMonoidHom.mem_ker,map_sub,map_nsmul,hy,ey,← map_nsmul,hQ,sub_self]
  obtain ⟨u,hu⟩ := (rational_nsmul_bijective N pos).2 (ker ⟨_,hd⟩)
  have hv : N • ker.symm u = ⟨_,hd⟩ := by
    apply ker.injective
    rw [map_nsmul,ker.apply_symm_apply]
    exact hu
  let y₀ := y + (ker.symm u).val
  have py : p y₀ = π Q := by
    rw [show y₀ = y + (ker.symm u).val from rfl,map_add,ey,
      show p (ker.symm u).val = 0 from (ker.symm u).property,add_zero]
  have ny : N • y₀ = Y := by
    have eq : N • (ker.symm u).val = Y - N • y := congrArg Subtype.val hv
    unfold y₀
    rw [smul_add,eq,add_sub_cancel]
  let d := AddEquiv.ofBijective (torsionProjection N p) (vectorDiskProjection p surj ker N pos)
  let β := (killedBy N E).subtype.comp d.symm.toAddMonoidHom
  have hb (a : killedBy N B) : p (β a) = a.val := congrArg Subtype.val (d.apply_symm_apply a)
  obtain ⟨h,proj,base,_,_⟩ := rankArchGeneratedLift N π Q R hQ free p y₀ py β hb
  have hy₀ (x : U) (hx : x.val = R) : h x = Y := (base x hx).trans ny
  refine ⟨h,proj,hy₀,?_,?_⟩
  · intro x
    obtain ⟨b,hb',a,ha,eq⟩ := AddSubgroup.mem_sup.mp x.property
    obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb'
    have ex : N • x.val = k • R := by
      rw [← eq,smul_add,show N • a = 0 from ha,add_zero,smul_comm,hQ]
    have hr : R ∈ U := by
      rw [← hQ]
      exact U.nsmul_mem (show Q ∈ U from (show AddSubgroup.zmultiples Q ≤ U from le_sup_left) (AddSubgroup.mem_zmultiples Q)) N
    have hx : N • x = k • (⟨R,hr⟩ : U) := Subtype.ext ex
    exact ⟨k,by rw [← map_nsmul,hx,map_zsmul,hy₀ _ rfl],ex⟩
  · intro x hx hz
    have he : N • h x = 0 := by rw [← map_nsmul,hx,map_zero]
    exact congrArg Subtype.val (d.injective (show d ⟨h x,he⟩ = d 0 from
      Subtype.ext ((proj x).trans (hz.trans (map_zero p).symm))))
#print axioms rankArchGeneratedVector
end Q484.Height

