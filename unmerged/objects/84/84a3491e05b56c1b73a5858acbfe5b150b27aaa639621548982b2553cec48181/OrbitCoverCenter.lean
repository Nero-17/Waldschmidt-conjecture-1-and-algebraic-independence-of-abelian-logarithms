import Q484.HeightFull.PointCoordinates
import Q484.HeightFull.SectionRatio

namespace Q484.Height.PointBiextension
variable {A C L : Type} [AddCommGroup A] [AddCommGroup C] [Field L] [Algebra L ℂ]
  {D : PointBiextension A L} {ι : A →+ C} {u : ℂ →+ C} {Λ η : ℤ × ℤ →+ ℂ}
  (V : D.Coordinates ι u Λ η)

include V

theorem center_translate {b : A} (x : D.H b) (m : Additive Lˣ) {z w : ℂ}
    (hb : ι b = u w) (hx : ι (D.π b x) = u z) :
    V.value b (x + D.j b m) z w =
      V.value b x z w * algebraMap L ℂ (m.toMul : L) := by
  have h := V.left b m 0 w hb
  simp only [map_zero,zero_mul,Complex.exp_zero,mul_one] at h
  have ht := V.first b x (D.j b m) z 0 w hb hx (by
    rw [(D.ker b _).mpr ⟨m,rfl⟩,map_zero,map_zero])
  rw [add_zero,← h] at ht
  exact ht

variable [IsAlgClosed L]

theorem center_section (N : ℕ) (hn : 0 < N) (q b : A) (hq : N • q = b)
    (φ : nPullback N (D.π q) ≃+ D.H b)
    (hφ : ∀ x, φ (pullDiagonal N (D.π q) x) = D.power N q b hq x)
    (a : killedBy N A) (v : ℤ × ℤ) (w : ℂ)
    (ha : ι a.val = u (Λ v / N)) (hw : ι q = u w) :
    V.value b (φ (pullbackSection N (D.π q) a).val) (Λ v / N) (N • w) =
      Complex.exp (-(η v * w)) := by
  obtain ⟨x,hx⟩ := D.surj q a.val
  obtain ⟨m,hm⟩ := (D.ker q (N • x)).mp (by rw [map_nsmul,hx]; exact a.property)
  have hxa := (congrArg ι hx).trans ha
  have hb : ι b = u (N • w) := by rw [← hq,map_nsmul,hw,map_nsmul]
  have hθ := (congrArg ι (D.overBase N q b hq x)).trans hxa
  have h := first_power V N _ _ _ _ hw hxa
  rw [nsmul_eq_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),← hm] at h
  have he := V.left q m v w hw
  rw [h] at he
  have hs := section_ratio N hn (D.j q) (D.π q) (D.j b) (D.power N q b hq)
    φ (D.ker q) (D.scalar N q b hq) hφ a x m hx hm.symm
  rw [hs,sub_eq_add_neg,← map_neg,center_translate V _ _ hb hθ,V.second _ _ _ _ _ _ _ hw hxa]
  change _ * algebraMap L ℂ ((m.toMul⁻¹ : Lˣ) : L) = _
  rw [Units.val_inv_eq_inv_val,map_inv₀,← div_eq_mul_inv,
    div_eq_iff ((map_ne_zero (algebraMap L ℂ)).mpr m.toMul.ne_zero),he,
    mul_left_comm,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]

end Q484.Height.PointBiextension
