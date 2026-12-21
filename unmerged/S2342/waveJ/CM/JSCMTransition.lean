import JKSection
namespace Q484.JointCrystal

def cm_torsion_inclusion {n m : ℕ} (h : n ∣ m)
    (B : Type*) [AddCommGroup B] :
    localTorsion n B →+ localTorsion m B where
  toFun x := ⟨x.val, by
    change m • x.val = 0
    have hx : n • x.val = 0 := x.property
    obtain ⟨k, rfl⟩ := h
    rw [Nat.mul_comm, mul_smul, hx, smul_zero]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem cm_section_transition {B G : Type*} [AddCommGroup B] [AddCommGroup G]
    (n m k : ℕ) (hm : m = n * k)
    (H : B → G)
    (sn : localTorsion n B →+ G) (sm : localTorsion m B →+ G)
    (hn : ∀ z : localTorsion n B, z.val ≠ 0 → sn z = H z.val)
    (hs : ∀ z : localTorsion m B, z.val ≠ 0 → sm z = H z.val)
    (x : localTorsion m B) (y : localTorsion n B) (e : y.val = k • x.val) :
    sn y = k • sm x := by
  have h : n ∣ m := ⟨k, hm⟩
  have hy : cm_torsion_inclusion h B y = k • x := Subtype.ext e
  rw [← map_nsmul, ← hy]
  by_cases hz : y.val = 0
  · have ey : y = 0 := Subtype.ext hz
    rw [ey, map_zero, map_zero, map_zero]
  · exact (hn y hz).trans (hs (cm_torsion_inclusion h B y) hz).symm

theorem cm_lift_family {G H I : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G →+ H) (x : G) (d : I → ℕ) (y : I → H)
    (unique : ∀ i, ∃! w : G, d i • w = x ∧ e w = y i)
    (compat : ∀ i j k, d j = d i * k → y i = k • y j) :
    ∃ z : I → G, (∀ i, d i • z i = x ∧ e (z i) = y i) ∧
      ∀ i j k, d j = d i * k → z i = k • z j := by
  choose z hz using fun i => (unique i).exists
  refine ⟨z, hz, ?_⟩
  intro i j k h
  apply (unique i).unique (hz i)
  constructor
  · rw [← mul_smul, ← h, (hz j).1]
  · rw [map_nsmul, (hz j).2, ← compat i j k h]

end Q484.JointCrystal
