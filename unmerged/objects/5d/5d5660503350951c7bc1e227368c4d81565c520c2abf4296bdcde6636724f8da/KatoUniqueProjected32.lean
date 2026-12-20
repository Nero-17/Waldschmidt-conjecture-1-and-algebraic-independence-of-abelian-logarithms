
import Q484.SignedFull.KatoProjectAgree31
namespace Q484.Signed
local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ₀" => (Ω ≃ₐ[ℚ] Ω)
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
theorem katoAgree29 {p : ℕ} [Fact p.Prime] {D H V : Type}
    [AddCommGroup D] [AddCommGroup H] [AddCommGroup V]
    [Module (PowerSeries ℤ_[p]) D] [Module (PowerSeries ℤ_[p]) H]
    [Module ℚ_[p] H] [Module ℚ_[p] V]
    (f : D →ₗ[PowerSeries ℤ_[p]] H)
    [IsLocalizedModule (Submonoid.powers (p : PowerSeries ℤ_[p])) f]
    (a b : H →ₗ[ℚ_[p]] V) (h : ∀ x, a (f x) = b (f x)) : a = b := by
  apply LinearMap.ext
  intro y
  obtain ⟨n,x,hx⟩ := katoClearRational23 (p := p) f y
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have he : (p : ℚ_[p]) ^ n • a y = (p : ℚ_[p]) ^ n • b y := by
    rw [← map_smul, ← map_smul, hx, h]
  simpa only [inv_smul_smul₀ (pow_ne_zero n hp)] using
    congrArg (fun z : V => ((p : ℚ_[p]) ^ n)⁻¹ • z) he
def katoUniqueResult32 (p : ℕ) [Fact p.Prime] {D U : Type}
    [AddCommGroup D] [AddCommGroup U]
    (R : D →+ U) (C : U →+ D) (A : (ZMod p)ˣ → U →+ U) : Prop :=
    ∀ {H V : Type} [AddCommGroup H] [AddCommGroup V]
    [Module ℤ_[p] D] [Module ℤ_[p] U] [Module ℤ_[p] H] [Module ℤ_[p] V]
    [Module ℚ_[p] H] [Module ℚ_[p] V]
    [Module (PowerSeries ℤ_[p]) D] [Module (PowerSeries ℤ_[p]) U]
    [Module (PowerSeries ℤ_[p]) H] [Module (PowerSeries ℤ_[p]) V]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) D]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) U]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) H]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) V]
    [IsScalarTower ℤ_[p] ℚ_[p] H] [IsScalarTower ℤ_[p] ℚ_[p] V]
    (f : D →ₗ[PowerSeries ℤ_[p]] H) (g : U →ₗ[PowerSeries ℤ_[p]] V)
    [IsLocalizedModule (Submonoid.powers (p : PowerSeries ℤ_[p])) f]
    [IsLocalizedModule (Submonoid.powers (p : PowerSeries ℤ_[p])) g],
    ∃ (act : (ZMod p)ˣ →* (V ≃ₗ[ℚ_[p]] V)) (res : H →ₗ[ℚ_[p]] V) (cor : V →ₗ[ℚ_[p]] H),
      (∀ b, res (f b) = g (R b)) ∧ (∀ b, cor (g b) = f (C b)) ∧
      (∀ x b, act x (g b) = g (A x b)) ∧
      (∀ y, res (cor y) = ∑ x : (ZMod p)ˣ, act x y) ∧
      (∀ y, cor (res y) = (Fintype.card (ZMod p)ˣ : ℚ_[p]) • y) ∧
      ∃ e : H ≃ₗ[ℚ_[p]] katoFixed29 act, (∀ y, (e y).val = res y) ∧
        (∀ v, e.symm v = ((↑(p-1) : ℚ_[p])⁻¹) • cor v.val) ∧
        ∀ (a : (ZMod p)ˣ →* (V ≃ₗ[ℚ_[p]] V)) (r : H →ₗ[ℚ_[p]] V) (c : V →ₗ[ℚ_[p]] H),
        (∀ b, r (f b) = g (R b)) → (∀ b, c (g b) = f (C b)) →
        (∀ x b, a x (g b) = g (A x b)) →
        a = act ∧ r = res ∧ c = cor ∧ ∀ v : V,
          let positive := ((↑(p-1) : ℚ_[p])⁻¹) • c v
          let projected := ((↑(p-1) : ℚ_[p])⁻¹) • ∑ x : (ZMod p)ˣ, a x v
          ∃ hv : projected ∈ katoFixed29 act, e positive = ⟨projected,hv⟩ ∧
            e.symm ⟨projected,hv⟩ = positive

theorem katoUniqueOfFixed32 {p : ℕ} [Fact p.Prime] {D U : Type}
    [AddCommGroup D] [AddCommGroup U]
    {R : D →+ U} {C : U →+ D} {A : (ZMod p)ˣ → U →+ U}
    (t : katoFixedResult29 p R C A) : katoUniqueResult32 p R C A := by
  unfold katoUniqueResult32
  intro H V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g _ _
  unfold katoFixedResult29 at t
  obtain ⟨act,res,cor,hr,hc,ha,tr,deg,e,he,hi⟩ := t f g
  refine ⟨act,res,cor,hr,hc,ha,tr,deg,e,he,hi,?_⟩
  intro a r c hr' hc' ha'
  have er := katoAgree29 (p := p) f r res (fun b => (hr' b).trans (hr b).symm)
  have ec := katoAgree29 (p := p) g c cor (fun b => (hc' b).trans (hc b).symm)
  have ea : a = act := by
    apply MonoidHom.ext
    intro x
    have h := katoAgree29 (p := p) g (a x).toLinearMap (act x).toLinearMap
      (fun b => (ha' x b).trans (ha x b).symm)
    exact LinearEquiv.ext (fun y => LinearMap.congr_fun h y)
  refine ⟨ea,er,ec,?_⟩
  subst a
  subst c
  exact fun v => katoProjectAgree31 act res cor tr e he v

theorem katoUniqueProjected32 (p : ℕ) [Fact p.Prime] {M : Type}
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ₀ M] [ContinuousSMul Γ₀ M] [CompactSpace M] [T2Space M]
    (sep : ∀ x : M, (∀ n : ℕ, ∃ y : M, (p ^ n : ℕ) • y = x) → x = 0) :
    let π := fun n => (katoTameActual27 p).comp (cyclotomicLayer p n).subtype
    ∃ (d : ∀ n, katoHOne22 (cyclotomicLayer p (n+1)) M →+ katoHOne22 (cyclotomicLayer p n) M)
      (u : ∀ n, katoHOne22 (π (n+1)).ker M →+ katoHOne22 (π n).ker M)
      (C : katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 (cyclotomicLayer p n) M) d)
      (R : katoCompatible22 (A := fun n => katoHOne22 (cyclotomicLayer p n) M) d →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u)
      (A : (ZMod p)ˣ → katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u),
      (∀ b, R (C b) = ∑ x : (ZMod p)ˣ, A x b) ∧
      (∀ b, C (R b) = Fintype.card (ZMod p)ˣ • b) ∧ katoUniqueResult32 p R C A := by
  classical
  intro π
  refine Exists.imp (fun d hd => ?_) (katoActualFixed29 (M := M) p sep)
  refine Exists.imp (fun u hu => ?_) hd
  refine Exists.imp (fun C hc => ?_) hu
  refine Exists.imp (fun R hr => ?_) hc
  refine Exists.imp (fun A ha => ?_) hr
  exact ⟨ha.1,ha.2.1,katoUniqueOfFixed32 ha.2.2⟩

#print axioms katoUniqueProjected32
end Q484.Signed
