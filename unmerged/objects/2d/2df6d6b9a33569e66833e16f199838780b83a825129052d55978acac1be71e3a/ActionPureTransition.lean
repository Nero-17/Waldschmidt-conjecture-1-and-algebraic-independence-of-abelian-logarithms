import Q484.HeightFull.OpenImagePure

namespace Q484.Height
open Q484.JointCrystal
noncomputable section
variable {N : ℕ} {D Γ : Type} [AddCommGroup D] [Group Γ] [DistribMulAction Γ D]

private def periodTransition (b c : killedBy N D ≃+ ZMod N × ZMod N)
    (X : Mat2 (ZMod N)) : Mat2 (ZMod N) :=
  Matrix.of fun i j => if i = 0 then (c (b.symm (X 0 j,X 1 j))).1
    else (c (b.symm (X 0 j,X 1 j))).2

private theorem periodTransition_mul (b c : killedBy N D ≃+ ZMod N × ZMod N)
    (X : Mat2 (ZMod N)) : periodTransition b c X = periodTransition b c 1 * X := by
  let f := (b.symm.trans c).toAddMonoidHom.toZModLinearMap N
  have he (j : Fin 2) : f (X 0 j,X 1 j) =
      X 0 j • f (1,0) + X 1 j • f (0,1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Prod.ext <;> simp
  have hf (j : Fin 2) : c (b.symm (X 0 j,X 1 j)) =
      X 0 j • c (b.symm (1,0)) + X 1 j • c (b.symm (0,1)) := he j
  ext i j
  fin_cases i <;> simp [periodTransition,Matrix.mul_apply,Fin.sum_univ_two,hf] <;> ring

private theorem periodTransition_inv (b c : killedBy N D ≃+ ZMod N × ZMod N) :
    periodTransition b c 1 * periodTransition c b 1 = 1 := by
  rw [← periodTransition_mul]
  ext i j
  fin_cases i <;> simp [periodTransition] <;> rfl

private theorem transition_conj (b c : killedBy N D ≃+ ZMod N × ZMod N) (g : Γ) :
    pureBlock N c g 1 = periodTransition b c 1 * pureBlock N b g (periodTransition c b 1) := by
  rw [← periodTransition_mul b c]
  ext i j
  fin_cases i <;> simp [periodTransition,pureBlock,Q484.Height.pureColumn]

private theorem transition_reduce {m : ℕ} (h : m ∣ N)
    (b c : killedBy N D ≃+ ZMod N × ZMod N)
    (u v : killedBy m D ≃+ ZMod m × ZMod m)
    (hb : pureCompatible h b u) (hc : pureCompatible h c v) :
    (ZMod.castHom h (ZMod m)).mapMatrix (periodTransition b c 1) =
      periodTransition u v 1 := by
  let f := ZMod.castHom h (ZMod m)
  have he (x : ZMod N × ZMod N) :
      (f (c (b.symm x)).1, f (c (b.symm x)).2) = v (u.symm (f x.1, f x.2)) := by
    apply v.symm.injective
    rw [AddEquiv.symm_apply_apply]
    apply Subtype.ext
    exact (hc (c (b.symm x))).trans (by rw [AddEquiv.symm_apply_apply]; exact (hb x).symm)
  have ht : (periodTransition b c 1).map f =
      periodTransition u v ((1 : Mat2 (ZMod N)).map f) := by
    ext i j
    have hj := he ((1 : Mat2 (ZMod N)) 0 j, (1 : Mat2 (ZMod N)) 1 j)
    fin_cases i
    · exact congrArg Prod.fst hj
    · exact congrArg Prod.snd hj
  change f.mapMatrix (periodTransition b c 1) = _
  change f.mapMatrix (periodTransition b c 1) = periodTransition u v (f.mapMatrix 1) at ht
  rwa [map_one] at ht

attribute [local instance] primeFact weierstrassAction
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
  [Algebra L ℂ] {W : WeierstrassCurve.Affine K} (d e : CurveBetti W L)

private theorem transition_lift (p : Nat.Primes) :
    ∃ B : Mat2 ℤ_[p.val], ∀ n : ℕ, (PadicInt.toZModPow n).mapMatrix B =
      periodTransition (d.basis _ (pow_ne_zero n p.property.ne_zero))
        (e.basis _ (pow_ne_zero n p.property.ne_zero)) 1 := by
  have h (i j : Fin 2) := tateEntry (p := p.val)
    (fun n => periodTransition (d.basis _ (pow_ne_zero n p.property.ne_zero))
      (e.basis _ (pow_ne_zero n p.property.ne_zero)) 1 i j)
    (fun m n h => congrArg (fun M : Mat2 (ZMod (p.val^m)) => M i j)
      (transition_reduce (pow_dvd_pow p.val h) _ _ _ _
        (d.compatible (pow_ne_zero _ p.property.ne_zero) (pow_ne_zero _ p.property.ne_zero) _)
        (e.compatible (pow_ne_zero _ p.property.ne_zero) (pow_ne_zero _ p.property.ne_zero) _)))
  choose a ha using h
  exact ⟨Matrix.of a,fun n => Matrix.ext fun i j => ha i j n⟩

private def transitionMatrix (p : Nat.Primes) := (transition_lift d e p).choose

private theorem entry_ext (p : Nat.Primes) (A B : Mat2 ℤ_[p.val])
    (h : ∀ n : ℕ, (PadicInt.toZModPow n).mapMatrix A = (PadicInt.toZModPow n).mapMatrix B) :
    A = B := by
  apply Matrix.ext
  intro i j
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  exact congrArg (fun M : Mat2 (ZMod (p.val^n)) => M i j) (h n)

private theorem transition_inv (p : Nat.Primes) :
    transitionMatrix d e p * transitionMatrix e d p = 1 := by
  apply entry_ext p
  intro n
  unfold transitionMatrix
  rw [map_mul,map_one,(transition_lift d e p).choose_spec n,
    (transition_lift e d p).choose_spec n,periodTransition_inv]

theorem actionPureConjugate :
    ∃ U : ∀ p : Nat.Primes, (Mat2 ℤ_[p.val])ˣ,
      ∀ g, e.tate g = U * d.tate g * U⁻¹ := by
  refine ⟨fun p => ⟨transitionMatrix d e p,transitionMatrix e d p,
    transition_inv d e p,transition_inv e d p⟩,?_⟩
  intro g
  funext p
  apply Units.ext
  change e.tateMatrix g p = transitionMatrix d e p * d.tateMatrix g p * transitionMatrix e d p
  apply entry_ext p
  intro n
  unfold transitionMatrix
  rw [map_mul,map_mul,(transition_lift d e p).choose_spec n,
    (transition_lift e d p).choose_spec n,d.tateSpec,e.tateSpec,mul_assoc]
  rw [← d.finiteAction]
  exact transition_conj _ _ g

theorem actionPureOpenTransfer [Algebra.IsAlgebraic K L] [IsGalois K L]
    (index : d.tate.range.FiniteIndex) : IsOpen (Set.range e.tate) := by
  obtain ⟨U,hU⟩ := actionPureConjugate d e
  have he : Set.range e.tate =
      (fun A => U⁻¹ * A * U) ⁻¹' Set.range d.tate := by
    ext A
    change (∃ g, e.tate g = A) ↔ ∃ g, d.tate g = U⁻¹ * A * U
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨g,by rw [hU]; group⟩
    · rintro ⟨g,hg⟩
      exact ⟨g,by rw [hU,hg]; group⟩
  rw [he]
  exact (curveBetti_open_of_index d index).preimage
    ((continuous_const.mul continuous_id).mul continuous_const)

#print axioms actionPureOpenTransfer

end
end Q484.Height
