import Q484.HeightFull.OrbitCoverCenterLabels
namespace Q484.Height.PointBiextension
variable {A C L : Type} [AddCommGroup A] [AddCommGroup C] [Field L] [Algebra L ℂ]
  {D : PointBiextension A L} {ι : A →+ C} {u : ℂ →+ C} {Λ η : ℤ × ℤ →+ ℂ}
  (V : D.Coordinates ι u Λ η)


variable [IsAlgClosed L]
include V


theorem center_all_powers (N : ℕ) (hn : 0 < N) (q b : A) (hq : N • q = b)
    (w : ℂ) (hw : ι q = u w) :
    ∃ e : (killedBy N A × killedBy N (Additive Lˣ)) ≃+ killedBy N (D.H b),
      (∀ a m, D.π b (e (a,m)).val = a.val) ∧
      (∀ m, (e (0,m)).val = D.j b m.val) ∧
      ∀ (d : ℕ) (b' : A) (h : d • b = b'),
      let t := (torsionProjection N (D.power d b b' h)).comp e.toAddMonoidHom
      (∀ a m, D.π b' (t (a,m)).val = a.val) ∧
      (∀ m, (t (0,m)).val = D.j b' (d • m.val)) ∧
      ∀ a m v, ι a.val = u (Λ v / N) →
        V.value b' (t (a,m)).val (Λ v / N) (d • (N • w)) =
          Complex.exp (-(η v * (d • w))) * algebraMap L ℂ (m.val.toMul : L)^d := by
  obtain ⟨e,hπ,hj,hv⟩ := center_labels V N hn q b hq w hw
  refine ⟨e,hπ,hj,?_⟩
  intro d b' h t
  refine ⟨fun a m => (D.overBase d b b' h (e (a,m)).val).trans (hπ a m),?_,?_⟩
  · intro m
    change D.power d b b' h (e (0,m)).val = _
    rw [hj,D.scalar]
  · intro a m v ha
    have hb : ι b = u (N • w) := by rw [← hq,map_nsmul,hw,map_nsmul]
    change V.value b' (D.power d b b' h (e (a,m)).val) _ _ = _
    rw [V.second _ _ _ _ _ _ _ hb ((congrArg ι (hπ a m)).trans ha),hv a m v ha,
      mul_pow,← Complex.exp_nat_mul,nsmul_eq_mul]
    congr 2
    ring

end Q484.Height.PointBiextension
