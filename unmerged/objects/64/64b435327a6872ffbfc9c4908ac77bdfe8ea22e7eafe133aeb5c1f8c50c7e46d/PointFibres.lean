import Q484.HeightFull.PointBiextension

namespace Q484.Height.PointBiextension
variable {A T L Γ : Type} [AddCommGroup A] [AddCommGroup T] [Field L]
  [Group Γ] [DistribMulAction Γ A] [DistribMulAction Γ T]
  (D : PointBiextension A L) (N : ℕ) (P : A) (q : PullIndex N P) (base : ∀ g : Γ, g • P = P)
  (i : Additive Lˣ →+ T) (p : T →+ A)
  (e : killedBy N A →+ (killedBy N A →+ killedBy N (Additive Lˣ)))

set_option maxHeartbeats 2000000
def fibres
    (f : D.H P ≃+ T)
    (fi : ∀ m, f (D.j P m) = i m)
    (fp : ∀ y, p (f y) = D.π P y)
    (lift : ∀ g : Γ, D.H q.val →+ D.H (g • q.val))
    (comm : ∀ (g : Γ) y, g • D.π q.val y = D.π (g • q.val) (lift g y))
    (natural : ∀ (g : Γ) y,
      f (D.power N _ P (pullIndexTranslate N P base g q).property (lift g y)) =
      g • f (D.power N _ P q.property y))
    (ratio : ∀ t a : killedBy N A, ∃ (x : D.H t.val) (m : Additive Lˣ),
      D.π t.val x = a.val ∧ N • x = D.j t.val m ∧ D.toricPower N t x - m = (e a t).val) :
    BiextensionFibres N P q base i p e where
  H r := D.H r.val
  π r := D.π r.val
  j r := D.j r.val
  surj r := D.surj _
  inj r := D.inj _
  ker r := D.ker _
  θ r := f.toAddMonoidHom.comp (D.power N r.val P r.property)
  overBaseMap r x := (fp _).trans (D.overBase _ _ _ _ _)
  scalar r m := (congrArg f (D.scalar N r.val P r.property m)).trans (fi _)
  lift := lift
  comm := comm
  natural := natural
  K t := D.H t.val
  s t := D.π t.val
  k t := D.j t.val
  full t := D.surj _
  mono t := D.inj _
  exactK t := D.ker _
  χ := D.toricPower N
  scale := D.toricPower_scalar N
  weil t a := D.weil_on_torsion N t a _ (ratio t a)
  F r t h := D.sum q.val t.val r.val (by rw [← h,add_sub_cancel])
  first r t h z := D.first _ _ _ _ _
  second r t h z := by
    have hs : q.val + t.val = r.val := by rw [← h,add_sub_cancel]
    have eq := D.distributive N q.val t.val r.val P 0 P hs (add_zero P)
      q.property t.property r.property z
    exact (congrArg f (eq.trans (D.right P (add_zero P) _))).trans
      ((map_add f _ _).trans (congrArg (_ + ·) (fi _)))

end Q484.Height.PointBiextension
