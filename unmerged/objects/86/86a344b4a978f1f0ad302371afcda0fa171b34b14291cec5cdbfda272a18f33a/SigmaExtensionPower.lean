import Q484.HeightFull.SigmaExtensionGroup

namespace Q484.Height.SigmaExtension
variable {A L : Type} [AddCommGroup A] [Field L] (E : SigmaExtension A L)
set_option maxHeartbeats 2000000

def correction : ℕ → A → A → Additive Lˣ
  | 0, _, _ => 0
  | n+1, a, x => correction n a x + E.μ (n • a) a x

theorem correction_zero (n : ℕ) (a : A) : E.correction n a 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [correction, ih, E.axis, add_zero]

theorem correction_first (n : ℕ) (a x y : A) :
    n • E.μ x y a + E.correction n a (x+y) =
      E.correction n a x + E.correction n a y + E.μ x y (n • a) := by
  induction n with
  | zero => simp [correction,E.axis]
  | succ n ih =>
    simp only [correction, succ_nsmul]
    rw [eq_sub_of_add_eq' ih, eq_sub_of_add_eq' (E.square (n • a) a x y)]
    abel

theorem four (a b c d t : A) :
    E.μ a b t + E.μ c d t + E.μ (a+b) (c+d) t =
    E.μ a c t + E.μ b d t + E.μ (a+c) (b+d) t := by
  rw [add_assoc, ← E.assoc (a+b) c d, ← add_assoc, E.assoc a b c,
      add_right_comm a b c, E.symm b c, add_comm b c, ← E.assoc a c b,
      add_assoc, E.assoc (a+c) b d, ← add_assoc]

theorem correction_second (n : ℕ) (a b x : A) :
    n • E.μ a b x + E.correction n (a+b) x =
      E.correction n a x + E.correction n b x + E.μ (n • a) (n • b) x := by
  induction n with
  | zero => simp [correction,E.zero]
  | succ n ih =>
    simp only [correction, succ_nsmul, smul_add]
    rw [eq_sub_of_add_eq' ih, eq_sub_of_add_eq' (E.four (n • a) (n • b) a b x)]
    abel

def power (n : ℕ) (a b : A) (h : n • a = b) : E.Point a →+ E.Point b :=
  AddMonoidHom.mk' (fun x => ⟨x.base, n • x.value + E.correction n a x.base⟩) (by
    intro x y
    apply Point.ext
    · rfl
    · change n • (x+y).value + E.correction n a (x+y).base =
        (n • x.value + E.correction n a x.base) + (n • y.value + E.correction n a y.base) +
          E.μ x.base y.base b
      simp only [add_value,add_base,nsmul_add,← h]
      rw [eq_sub_of_add_eq' (E.correction_first n a x.base y.base)]
      abel)

def model : PointBiextension A L where
  H := E.Point
  π := E.projection
  j := E.unitMap
  surj _ x := ⟨⟨x,0⟩,rfl⟩
  inj _ := fun _ _ h => congrArg Point.value h
  ker b x := by
    constructor
    · intro h
      exact ⟨x.value,Point.ext h.symm rfl⟩
    · rintro ⟨m, rfl⟩
      rfl
  trivial := E.trivial
  unit _ := rfl
  sum := E.second
  first _ _ _ _ _ := rfl
  right a h z := by
    apply Point.ext
    · exact (add_zero _).symm
    · change z.val.1.value + z.val.2.value + E.μ a 0 z.val.1.base =
        z.val.1.value + z.val.2.value + E.μ z.val.1.base 0 a
      rw [E.zero_right, E.zero_right]
  power := E.power
  overBase _ _ _ _ _ := rfl
  scalar n a b h m := by
    apply Point.ext
    · rfl
    · change n • m + E.correction n a 0 = n • m
      rw [E.correction_zero,add_zero]
  distributive n a b c a' b' c' h h' ha hb hc z := by
    apply Point.ext
    · rfl
    · have hz : z.val.1.base = z.val.2.base := z.property
      change n • (z.val.1.value + z.val.2.value + E.μ a b z.val.1.base) +
        E.correction n c z.val.1.base =
        (n • z.val.1.value + E.correction n a z.val.1.base) +
        (n • z.val.2.value + E.correction n b z.val.2.base) + E.μ a' b' z.val.1.base
      rw [← hz, ← h, ← ha, ← hb, nsmul_add, nsmul_add,
        eq_sub_of_add_eq' (E.correction_second n a b z.val.1.base)]
      abel

end Q484.Height.SigmaExtension
