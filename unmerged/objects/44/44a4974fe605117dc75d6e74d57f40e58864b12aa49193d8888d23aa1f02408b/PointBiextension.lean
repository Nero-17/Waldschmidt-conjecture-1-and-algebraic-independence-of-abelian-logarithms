import Q484.HeightFull.BiextensionFrame
namespace Q484.Height

variable {A L Γ : Type} [AddCommGroup A] [Field L] [Group Γ] [DistribMulAction Γ A]

/-- The two partial group laws on geometric points, with a rigidification
at zero. The second law is expressed on fibres of the first projection. -/
structure PointBiextension (A L : Type) [AddCommGroup A] [Field L] where
  H : A → Type
  [grp : ∀ b, AddCommGroup (H b)]
  π : ∀ b, H b →+ A
  j : ∀ b, Additive Lˣ →+ H b
  surj : ∀ b, Function.Surjective (π b)
  inj : ∀ b, Function.Injective (j b)
  ker : ∀ b x, π b x = 0 ↔ ∃ m, j b m = x
  trivial : H 0 →+ Additive Lˣ
  unit : ∀ m, trivial (j 0 m) = m
  sum : ∀ a b c : A, a + b = c → baerFibre (π a) (π b) →+ H c
  first : ∀ a b c h z, π c (sum a b c h z) = π a z.val.1
  right : ∀ a (h : a + 0 = a) z,
    sum a 0 a h z = z.val.1 + j a (trivial z.val.2)
  power : ∀ n : ℕ, ∀ a b : A, n • a = b → H a →+ H b
  overBase : ∀ n a b h x, π b (power n a b h x) = π a x
  scalar : ∀ n a b h m, power n a b h (j a m) = j b (n • m)
  distributive : ∀ (n : ℕ) a b c a' b' c' h h' ha hb hc z,
    power n c c' hc (sum a b c h z) = sum a' b' c' h'
      ⟨(power n a a' ha z.val.1, power n b b' hb z.val.2), by
        change π a' _ = π b' _
        rw [overBase,overBase]
        exact z.property⟩

attribute [instance] PointBiextension.grp

namespace PointBiextension
variable (D : PointBiextension A L) (N : ℕ)

def toricPower (t : killedBy N A) : D.H t.val →+ Additive Lˣ :=
  D.trivial.comp (D.power N t.val 0 t.property)

theorem toricPower_scalar (t : killedBy N A) (m : Additive Lˣ) :
    D.toricPower N t (D.j t.val m) = N • m := by
  exact (congrArg D.trivial (D.scalar N t.val 0 t.property m)).trans (D.unit _)


/-- Comparison of the two N-th powers at any lift is independent of
that lift. It suffices to evaluate the ratio at one vector per fibre. -/
theorem weil_on_torsion (t a : killedBy N A) (w : Additive Lˣ)
    (ratio : ∃ (x : D.H t.val) (m : Additive Lˣ),
      D.π t.val x = a.val ∧ N • x = D.j t.val m ∧ D.toricPower N t x - m = w)
    (y : D.H t.val) (hy : D.π t.val y = a.val) (ny : N • y = 0) :
    D.toricPower N t y = w := by
  obtain ⟨x,m,hx,nx,rfl⟩ := ratio
  obtain ⟨z,hz⟩ := (D.ker t.val (x-y)).mp (by rw [map_sub,hx,hy,sub_self])
  have he : N • z = m := D.inj _ (by rw [map_nsmul,hz,smul_sub,nx,ny,sub_zero])
  have ht := D.toricPower_scalar N t z
  rw [hz,map_sub,he] at ht
  rw [← ht,sub_sub_cancel]

end PointBiextension
end Q484.Height


