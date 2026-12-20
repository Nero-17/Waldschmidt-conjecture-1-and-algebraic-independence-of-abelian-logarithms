import Q484.HeightFull.OrbitCoverCenter
namespace Q484.Height.PointBiextension
variable {A C L : Type} [AddCommGroup A] [AddCommGroup C] [Field L] [Algebra L ℂ]
  {D : PointBiextension A L} {ι : A →+ C} {u : ℂ →+ C} {Λ η : ℤ × ℤ →+ ℂ}
  (V : D.Coordinates ι u Λ η)


variable [IsAlgClosed L]
include V

theorem center_labels (N : ℕ) (hn : 0 < N) (q b : A) (hq : N • q = b)
    (w : ℂ) (hw : ι q = u w) :
    ∃ e : (killedBy N A × killedBy N (Additive Lˣ)) ≃+ killedBy N (D.H b),
      (∀ a m, D.π b (e (a,m)).val = a.val) ∧
      (∀ m, (e (0,m)).val = D.j b m.val) ∧
      ∀ a m v, ι a.val = u (Λ v / N) →
        V.value b (e (a,m)).val (Λ v / N) (N • w) =
          Complex.exp (-(η v * w)) * algebraMap L ℂ (m.val.toMul : L) := by
  obtain ⟨φ,hφ,hp,_⟩ := biextension_descent_section N hn (D.j q) (D.π q) (D.j b)
    (D.π b) (D.power N q b hq) (D.surj q) (D.inj q) (D.inj b)
    (D.ker q) (D.ker b) (D.overBase N q b hq) (D.scalar N q b hq)
  let s := (torsionProjection N φ.toAddMonoidHom).comp (pullbackSection N (D.π q))
  have hs (a : killedBy N A) : D.π b (s a).val = a.val :=
    hp (pullbackSection N (D.π q) a).val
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
  · intro a m v ha
    change V.value _ (e (a,m)).val _ _ = _
    have hb : ι b = u (N • w) := by rw [← hq,map_nsmul,hw,map_nsmul]
    rw [he,center_translate V _ _ hb ((congrArg ι (hs a)).trans ha)]
    exact congrArg (· * algebraMap L ℂ (m.val.toMul : L))
      (center_section V N hn q b hq φ hφ a v w ha hw)

end Q484.Height.PointBiextension
