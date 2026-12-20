import Q484.SignedFull.KatoActualTransport28
namespace Q484.Signed
local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ₀" => (Ω ≃ₐ[ℚ] Ω)
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

def katoFixed29 {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[p] V]
    (act : (ZMod p)ˣ →* (V ≃ₗ[ℚ_[p]] V)) : Submodule ℚ_[p] V where
  carrier := {v | ∀ x, act x v = v}
  zero_mem' := fun x => map_zero _
  add_mem' := fun {v w} hv hw x => by rw [map_add, hv x, hw x]
  smul_mem' := fun a v hv x => by rw [map_smul, hv x]

theorem katoFixedEquiv29 {p : ℕ} [Fact p.Prime] {H V : Type}
    [AddCommGroup H] [AddCommGroup V] [Module ℚ_[p] H] [Module ℚ_[p] V]
    (act : (ZMod p)ˣ →* (V ≃ₗ[ℚ_[p]] V)) (res : H →ₗ[ℚ_[p]] V) (cor : V →ₗ[ℚ_[p]] H)
    (tr : ∀ y, res (cor y) = ∑ x : (ZMod p)ˣ, act x y)
    (deg : ∀ y, cor (res y) = (Fintype.card (ZMod p)ˣ : ℚ_[p]) • y) :
    ∃ e : H ≃ₗ[ℚ_[p]] katoFixed29 act, (∀ y, (e y).val = res y) ∧
      ∀ v, e.symm v = ((↑(p-1) : ℚ_[p])⁻¹) • cor v.val := by
  have hcard : Fintype.card (ZMod p)ˣ = p-1 := katoTameActual27_order p
  have hn : (↑(p-1) : ℚ_[p]) ≠ 0 := by
    rw [← hcard]
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have left (y : H) : ((↑(p-1) : ℚ_[p])⁻¹) • cor (res y) = y := by
    rw [deg, hcard, inv_smul_smul₀ hn]
  have fixed (v : V) (x : (ZMod p)ˣ) : act x (res (cor v)) = res (cor v) := by
    rw [tr, map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ (fun z => ?_)
    change act x (act z v) = act (x*z) v
    rw [map_mul]
    rfl
  have mem (y : H) : res y ∈ katoFixed29 act := by
    intro x
    calc
      act x (res y) = act x (res (((↑(p-1) : ℚ_[p])⁻¹) • cor (res y))) := by rw [left]
      _ = res y := by rw [map_smul, map_smul, fixed, ← map_smul, left]
  let e : H ≃ₗ[ℚ_[p]] katoFixed29 act :=
    { res.codRestrict (katoFixed29 act) mem with
      invFun := fun v => ((↑(p-1) : ℚ_[p])⁻¹) • cor v.val
      left_inv := left
      right_inv := by
        intro v
        apply Subtype.ext
        change res (((↑(p-1) : ℚ_[p])⁻¹) • cor v.val) = v.val
        have hv : ∀ x, act x v.val = v.val := v.property
        rw [map_smul, tr]
        simp only [hv, Finset.sum_const, Finset.card_univ, hcard]
        rw [← Nat.cast_smul_eq_nsmul ℚ_[p], inv_smul_smul₀ hn] }
  exact ⟨e, fun _ => rfl, fun _ => rfl⟩

def katoFixedResult29 (p : ℕ) [Fact p.Prime] {D U : Type}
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
        ∀ v, e.symm v = ((↑(p-1) : ℚ_[p])⁻¹) • cor v.val

theorem katoTransportFixed29 {p : ℕ} [Fact p.Prime] {D U : Type}
    [AddCommGroup D] [AddCommGroup U]
    {R : D →+ U} {C : U →+ D} {A : (ZMod p)ˣ → U →+ U}
    (t : katoTransportResult28 p R C A) : katoFixedResult29 p R C A := by
  unfold katoFixedResult29
  intro H V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g _ _
  unfold katoTransportResult28 at t
  obtain ⟨act,res,cor,hr,hc,ha,tr,deg⟩ := t f g
  exact ⟨act,res,cor,hr,hc,ha,tr,deg,katoFixedEquiv29 act res cor tr deg⟩

private theorem fixedFamilies32 {p : ℕ} [Fact p.Prime]
    {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, AddCommGroup (Y n)]
    (src : ∃ (d : ∀ n, X (n+1) →+ X n) (u : ∀ n, Y (n+1) →+ Y n)
      (C : katoCompatible22 (A := Y) u →+ katoCompatible22 (A := X) d)
      (R : katoCompatible22 (A := X) d →+ katoCompatible22 (A := Y) u)
      (A : (ZMod p)ˣ → katoCompatible22 (A := Y) u →+ katoCompatible22 (A := Y) u),
      (∀ b, R (C b) = ∑ x : (ZMod p)ˣ, A x b) ∧
      (∀ b, C (R b) = Fintype.card (ZMod p)ˣ • b) ∧ katoTransportResult28 p R C A) :
    ∃ (d : ∀ n, X (n+1) →+ X n) (u : ∀ n, Y (n+1) →+ Y n)
      (C : katoCompatible22 (A := Y) u →+ katoCompatible22 (A := X) d)
      (R : katoCompatible22 (A := X) d →+ katoCompatible22 (A := Y) u)
      (A : (ZMod p)ˣ → katoCompatible22 (A := Y) u →+ katoCompatible22 (A := Y) u),
      (∀ b, R (C b) = ∑ x : (ZMod p)ˣ, A x b) ∧
      (∀ b, C (R b) = Fintype.card (ZMod p)ˣ • b) ∧ katoFixedResult29 p R C A := by
  obtain ⟨d,u,C,R,A,tr,deg,t⟩ := src
  exact ⟨d,u,C,R,A,tr,deg,katoTransportFixed29 (p := p) (R := R) (C := C) (A := A) t⟩

theorem katoActualFixed29 (p : ℕ) [Fact p.Prime] {M : Type}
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
      (∀ b, C (R b) = Fintype.card (ZMod p)ˣ • b) ∧ katoFixedResult29 p R C A := by
  classical
  intro π
  exact fixedFamilies32 (p := p)
    (X := fun n => katoHOne22 (cyclotomicLayer p n) M)
    (Y := fun n => katoHOne22 (π n).ker M)
    (katoActualTransport28 (M := M) p sep)

#print axioms katoActualFixed29
end Q484.Signed
