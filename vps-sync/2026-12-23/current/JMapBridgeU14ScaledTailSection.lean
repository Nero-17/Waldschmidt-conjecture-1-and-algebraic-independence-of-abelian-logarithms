import Q484.HeightFull.Projection

namespace Q484.Height
noncomputable section

variable {p : ℕ} [Fact p.Prime] {I T Y : Type*}
  [AddCommGroup T] [Module ℤ_[p] T] [AddCommGroup Y] [Module ℤ_[p] Y]
  (φ : ((Option I → ℤ_[p]) × T) →ₗ[ℤ_[p]] Y) [Fintype I]

/- U14project, lines 2385–2391. Instantiate I with the first r−1 coordinates
   and none with the last, T with the original torsion summand, Y with
   the local module and φ with localization. Supply log from the local
   logarithm, q from its values on the free generators and a from the
   annihilator of its kernel. Discharge ht by torsion injectivity, hk
   by that annihilator, hq by the coordinate formula and hn by nonvanishing
   on the last generator. At U14lift, lines 2391–2395, use the same b and
   the unique S at d ≥ b for the common denominator. The actual localization
   data and the choice of integral basis still require the original calls. -/
theorem u14ScaledTailSection (log : Y →ₗ[ℤ_[p]] ℚ_[p]) (q : Option I → ℚ_[p]) (a : ℕ)
    (ht : Function.Injective (fun t : T => φ (0,t)))
    (hk : ∀ y, log y = 0 → (p : ℤ_[p]) ^ a • y = 0)
    (hq : ∀ x t, log (φ (x,t)) = ∑ i, q i * algebraMap ℤ_[p] ℚ_[p] (x i))
    (hn : q none ≠ 0) :
    Function.Injective (kernelTail φ) ∧
    ∃ b : ℕ, (∀ x : I → ℤ_[p], (p : ℤ_[p]) ^ b • x ∈ LinearMap.range (kernelTail φ)) ∧
      ∀ d : ℕ, b ≤ d →
        (∃! S : (I → ℤ_[p]) →ₗ[ℤ_[p]] LinearMap.ker φ,
          (kernelTail φ).comp S = (p : ℤ_[p]) ^ d • LinearMap.id) ∧
        ∀ S : (I → ℤ_[p]) →ₗ[ℤ_[p]] LinearMap.ker φ,
          (kernelTail φ).comp S = (p : ℤ_[p]) ^ d • LinearMap.id →
          S.comp (kernelTail φ) = (p : ℤ_[p]) ^ d • LinearMap.id := by
  obtain ⟨inj,b,hb⟩ := kernelTail_full φ log q a ht hk hq hn
  refine ⟨inj,b,hb,?_⟩
  intro d hd
  let P := kernelTail φ
  let F : (I → ℤ_[p]) →ₗ[ℤ_[p]] (I → ℤ_[p]) := (p : ℤ_[p]) ^ d • LinearMap.id
  have into (x : I → ℤ_[p]) : F x ∈ LinearMap.range P := by
    change (p : ℤ_[p]) ^ d • x ∈ LinearMap.range P
    rw [← Nat.sub_add_cancel hd, pow_add, mul_smul]
    exact (LinearMap.range P).smul_mem _ (hb x)
  let G := F.codRestrict (LinearMap.range P) into
  let e := LinearEquiv.ofInjective P inj
  let S := e.symm.toLinearMap.comp G
  have right : P.comp S = F := by
    apply LinearMap.ext
    intro x
    change P (e.symm (G x)) = (G x).val
    exact congrArg Subtype.val (e.apply_symm_apply (G x))
  constructor
  · refine ⟨S,right,?_⟩
    intro S' h
    apply LinearMap.ext
    intro x
    apply inj
    exact DFunLike.congr_fun (h.trans right.symm) x
  · intro S' h
    apply LinearMap.ext
    intro x
    apply inj
    change P (S' (P x)) = P ((p : ℤ_[p]) ^ d • x)
    rw [map_smul]
    exact DFunLike.congr_fun h (P x)

#print axioms u14ScaledTailSection
end
end Q484.Height
