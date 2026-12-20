import Q484.CrystalFull.TransportPowerKillGlue
namespace Q484.Crystal
noncomputable section
universe u
variable {R B C T U V S : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [CommRing U] [CommRing V] [CommRing S] [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra R U] [Algebra R V] [Algebra R S]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  [Algebra U S] [Algebra V S] [IsScalarTower R U S] [IsScalarTower R V S]

private def pkCommonUnopRing (B : Type u) [CommRing B] : Bᵐᵒᵖ →+* B where
  toFun := MulOpposite.unop
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' a b := mul_comm (MulOpposite.unop b) (MulOpposite.unop a)

local instance pkCommonRightModule (B : Type u) [CommRing B] [Algebra R B] :
    Module Bᵐᵒᵖ (KaehlerDifferential R B) :=
  Module.compHom _ (pkCommonUnopRing B)

local instance pkCommonCentral (B : Type u) [CommRing B] [Algebra R B] :
    IsCentralScalar B (KaehlerDifferential R B) := ⟨fun _ _ => rfl⟩

local instance pkCommonTower (B : Type u) [CommRing B] [Algebra R B] :
    IsScalarTower R Bᵐᵒᵖ (KaehlerDifferential R B) where
  smul_assoc r b x := by
    change (r • MulOpposite.unop b) • x = r • (MulOpposite.unop b • x)
    exact smul_assoc _ _ _



set_option maxHeartbeats 5000000
theorem transport_power_common {I : Ideal R} (g : DividedPowers I) (m : R) (hm : I = Ideal.span {m})
    {p n : ℕ} (hp : p.Prime) (hn : (p:R)^n = 0)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    [Algebra W.CoordinateRing T] [IsScalarTower R W.CoordinateRing T]
    (den : W.CoordinateRing) [IsLocalization.Away den T]
    (f : B →ₐ[R] U) (k : C →ₐ[R] V) (l r : T →ₐ[R] S)
    (hl : ∀ x, l (algebraMap B T x) = algebraMap U S (f x))
    (hr : ∀ y, r (algebraMap C T y) = algebraMap V S (k y))
    (hx : l (algebraMap W.CoordinateRing T (traceFrobX W)) -
      r (algebraMap W.CoordinateRing T (traceFrobX W)) ∈ I.map (algebraMap R S))
    (hy : l (algebraMap W.CoordinateRing T (traceFrobY W)) -
      r (algebraMap W.CoordinateRing T (traceFrobY W)) ∈ I.map (algebraMap R S)) :
    ∃ b : PrimitiveCover R B C T U V S PUnit.{u+1} PUnit.{u+1} (ULift.{u} Bool),
      b.realized g (p^n) ∧ b.left.f PUnit.unit = f ∧ b.right.f PUnit.unit = k := by
  let F : ULift.{u} Bool → T →ₐ[R] S := fun i => if i.down then r else l
  let L := fun i => (F i).comp (IsScalarTower.toAlgHom R W.CoordinateRing T)
  let x := fun i => L i (traceFrobX W)
  let y := fun i => L i (traceFrobY W)
  have base (i : ULift.{u} Bool) : (W.map (algebraMap R S)).Equation (x i) (y i) := by
    have eq := trace_transport_frob_basis_affine W
    rw [WeierstrassCurve.Affine.equation_iff] at eq ⊢
    unfold x y
    simpa only [WeierstrassCurve.Affine.map, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
      map_add, map_mul, map_sub, map_pow, map_zero, AlgHom.commutes] using congrArg (L i) eq
  choose a b bez using fun i => smooth_partials_coprime (W.map (algebraMap R S)) (base i)
  obtain ⟨d,pd⟩ := principalPD_exists g m hm (algebraMap R S) rfl
  obtain ⟨hs,_⟩ := trace_transport_pd_level S hp hn d
  have dif (v : ULift.{u} Bool → S) (h : v ⟨false⟩ - v ⟨true⟩ ∈ I.map (algebraMap R S)) :
      ∀ i j, v i - v j ∈ I.map (algebraMap R S) := by
    rintro ⟨_|_⟩ ⟨_|_⟩
    · simp
    · exact h
    · simpa only [neg_sub] using (I.map (algebraMap R S)).neg_mem h
    · simp
  obtain ⟨E,Q,eq⟩ := transport_power_primitive_open W den T g d rfl pd (pow_pos hp.pos n) hs
    x y a b (dif x hx) (dif y hy) base bez L (fun _ => rfl) (fun _ => rfl)
    (fun i => (show IsUnit (algebraMap W.CoordinateRing T den) from IsLocalization.Away.algebraMap_isUnit den).map (F i))
  have he (i) : E.f i = F i := by
    apply IsLocalization.algHom_ext (Submonoid.powers den)
    exact AlgHom.ext (eq i)
  refine transport_power_glue g f k E ⟨false⟩ ⟨true⟩ ?_ ?_ d (pow_pos hp.pos n) hs pd Q
  · rw [he]; exact hl
  · rw [he]; exact hr
#print axioms transport_power_common
end
end Q484.Crystal
