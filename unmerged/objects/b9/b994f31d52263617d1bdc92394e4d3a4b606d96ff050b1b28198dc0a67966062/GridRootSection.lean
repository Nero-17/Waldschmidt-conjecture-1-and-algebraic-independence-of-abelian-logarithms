import Q484.HeightFull.OrbitCoverCenter
namespace Q484.Height.PointBiextension
variable {A C L : Type} [AddCommGroup A] [AddCommGroup C] [Field L] [Algebra L ℂ]
  {D : PointBiextension A L} {ι : A →+ C} {u : ℂ →+ C} {Λ η : ℤ × ℤ →+ ℂ}
  (V : D.Coordinates ι u Λ η)



include V

theorem gridRootSection (N : ℕ) (hn : 0 < N) (q b : A) (hq : N • q = b)
    (w : ℂ) (hw : ι q = u w) :
    ∃ e : (killedBy N A × killedBy N (Additive Lˣ)) ≃+ killedBy N (D.H b),
      (∀ a m, D.π b (e (a,m)).val = a.val) ∧
      (∀ m, (e (0,m)).val = D.j b m.val) ∧
      ∀ a m v, ι a.val = u (Λ v / N) →
        V.value b (e (a,m)).val (Λ v / N) (N • w) =
          Complex.exp (-(η v * w)) * algebraMap L ℂ (m.val.toMul : L) := by
  choose x hx using fun a : killedBy N A => D.surj q a.val
  choose m hm using fun a : killedBy N A => (D.ker q (N • x a)).mp
    (by rw [map_nsmul,hx]; exact a.property)
  let y (a : killedBy N A) : killedBy N (D.H b) :=
    ⟨D.power N q b hq (x a) - D.j b (m a), by
      change N • (_ - _) = 0
      rw [smul_sub,← map_nsmul,← hm,D.scalar,map_nsmul,sub_self]⟩
  have hadd (a d : killedBy N A) : y (a+d) = y a + y d := by
    obtain ⟨r,hr⟩ := (D.ker q (x (a+d) - (x a + x d))).mp
      (by rw [map_sub,map_add,hx,hx,hx]; exact sub_self _)
    have e : m (a+d) - (m a + m d) = N • r := by
      apply D.inj q
      rw [map_sub,map_add,hm,hm,hm,map_nsmul,hr,smul_sub,smul_add]
    have f := congrArg (D.power N q b hq) hr
    rw [D.scalar,← e,map_sub,map_add,map_sub,map_add] at f
    apply Subtype.ext
    change D.power N q b hq (x (a+d)) - D.j b (m (a+d)) =
      (D.power N q b hq (x a) - D.j b (m a)) + (D.power N q b hq (x d) - D.j b (m d))
    rw [sub_eq_iff_eq_add.mp f.symm]
    abel
  let s : killedBy N A →+ killedBy N (D.H b) := AddMonoidHom.mk' y hadd
  have hs (a : killedBy N A) : D.π b (s a).val = a.val := by
    change D.π b (D.power N q b hq (x a) - D.j b (m a)) = _
    rw [map_sub,D.overBase,hx,(D.ker b _).mpr ⟨_,rfl⟩,sub_zero]
  let e := s.coprod (torsionProjection N (D.j b))
  have he (a : killedBy N A) (m : killedBy N (Additive Lˣ)) :
      (e (a,m)).val = (s a).val + D.j b m.val := rfl
  have hπ (a : killedBy N A) (m : killedBy N (Additive Lˣ)) :
      D.π b (e (a,m)).val = a.val := by
    rw [he,map_add,hs,(D.ker b _).mpr ⟨_,rfl⟩,add_zero]
  have inj : Function.Injective e := by
    rintro ⟨a,m⟩ ⟨a',m'⟩ h
    have h' := congrArg (fun z : killedBy N (D.H b) => D.π b z.val) h
    have ha : a = a' := Subtype.ext ((hπ a m).symm.trans (h'.trans (hπ a' m')))
    subst a'
    have hh := congrArg Subtype.val h
    rw [he,he,add_right_inj] at hh
    exact Prod.ext rfl (Subtype.ext (D.inj b hh))
  have surj : Function.Surjective e := by
    intro y
    let a := torsionProjection N (D.π b) y
    obtain ⟨m,hm⟩ := (D.ker b (y.val - (s a).val)).mp (by rw [map_sub,hs]; exact sub_self _)
    have hm₀ : N • m = 0 := by
      apply D.inj b
      rw [map_nsmul,hm,smul_sub,map_zero]
      exact (congrArg₂ (· - ·) (show N • y.val = 0 from y.property)
        (show N • (s a).val = 0 from (s a).property)).trans (sub_self _)
    refine ⟨(a,⟨m,hm₀⟩),Subtype.ext ?_⟩
    rw [he]
    exact (congrArg ((s a).val + ·) hm).trans (add_sub_cancel _ _)
  refine ⟨AddEquiv.ofBijective e ⟨inj,surj⟩,hπ,?_,?_⟩
  · intro m
    change (e (0,m)).val = _
    rw [he,map_zero]
    exact zero_add _
  · intro a k v ha
    change V.value _ (e (a,k)).val _ _ = _
    have hb : ι b = u (N • w) := by rw [← hq,map_nsmul,hw,map_nsmul]
    rw [he,center_translate V _ _ hb ((congrArg ι (hs a)).trans ha)]
    exact congrArg (· * algebraMap L ℂ (k.val.toMul : L))
      (by
        change V.value b (D.power N q b hq (x a) - D.j b (m a)) _ _ = _
        have hxa := (congrArg ι (hx a)).trans ha
        have hb : ι b = u (N • w) := by rw [← hq,map_nsmul,hw,map_nsmul]
        have hθ := (congrArg ι (D.overBase N q b hq (x a))).trans hxa
        have h := first_power V N _ _ _ _ hw hxa
        rw [nsmul_eq_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),← hm] at h
        have he := V.left q (m a) v w hw
        rw [h] at he
        rw [sub_eq_add_neg,← map_neg,center_translate V _ _ hb hθ,V.second _ _ _ _ _ _ _ hw hxa]
        change _ * algebraMap L ℂ (((m a).toMul⁻¹ : Lˣ) : L) = _
        rw [Units.val_inv_eq_inv_val,map_inv₀,← div_eq_mul_inv,
          div_eq_iff ((map_ne_zero (algebraMap L ℂ)).mpr (m a).toMul.ne_zero),he,
          mul_left_comm,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one])

#print axioms gridRootSection
end Q484.Height.PointBiextension

