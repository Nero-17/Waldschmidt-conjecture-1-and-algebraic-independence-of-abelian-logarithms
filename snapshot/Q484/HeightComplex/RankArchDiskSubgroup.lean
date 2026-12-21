import Mathlib

namespace Q484.Height
variable {G B : Type*} [AddCommGroup G] [AddCommGroup B]

def rankArchDiskSubgroup (π : G →+ B) (D : AddSubgroup B) (N : ℕ) : AddSubgroup G :=
  D.comap ((nsmulAddMonoidHom N).comp π)

variable {π : G →+ B} {D : AddSubgroup B} {N : ℕ} {R Q g : G}

@[simp] theorem rankArchDisk_mem :
    g ∈ rankArchDiskSubgroup π D N ↔ N • π g ∈ D := Iff.rfl

theorem rankArchDisk_R (hr : π R ∈ D) : R ∈ rankArchDiskSubgroup π D N :=
  rankArchDisk_mem.mpr (D.nsmul_mem hr N)

theorem rankArchDisk_Q (hr : π R ∈ D) {n : ℕ} (hq : N • Q = n • R) :
    Q ∈ rankArchDiskSubgroup π D N := by
  rw [rankArchDisk_mem,← map_nsmul,hq,map_nsmul]
  exact D.nsmul_mem hr n

theorem rankArchDisk_Q_int (hr : π R ∈ D) {n : ℤ} (hq : N • Q = n • R) :
    Q ∈ rankArchDiskSubgroup π D N := by
  rw [rankArchDisk_mem,← map_nsmul,hq,map_zsmul]
  exact D.zsmul_mem hr n

theorem rankArchDisk_torsion (π : G →+ B) (D : AddSubgroup B) (hg : N • g = 0) :
    g ∈ rankArchDiskSubgroup π D N := by
  rw [rankArchDisk_mem,← map_nsmul,hg,map_zero]
  exact D.zero_mem

theorem rankArchDisk_split (div : ∀ b ∈ D, ∃ c ∈ D, N • c = b)
    (hg : g ∈ rankArchDiskSubgroup π D N) :
    ∃ a c : B, N • a = 0 ∧ c ∈ D ∧ π g = a+c := by
  obtain ⟨c,hc,eq⟩ := div _ (rankArchDisk_mem.mp hg)
  exact ⟨π g-c,c,by rw [smul_sub,eq,sub_self],hc,(sub_add_cancel _ _).symm⟩

theorem rankArchDisk_split_surjective (sur : Function.Surjective (fun b : D => N • b))
    (hg : g ∈ rankArchDiskSubgroup π D N) :
    ∃ a c : B, N • a = 0 ∧ c ∈ D ∧ π g = a+c := by
  refine rankArchDisk_split ?_ hg
  intro b hb
  obtain ⟨c,hc⟩ := sur ⟨b,hb⟩
  exact ⟨c,c.property,congrArg Subtype.val hc⟩

#print axioms rankArchDisk_R
#print axioms rankArchDisk_Q
#print axioms rankArchDisk_Q_int
#print axioms rankArchDisk_torsion
#print axioms rankArchDisk_split_surjective
end Q484.Height

