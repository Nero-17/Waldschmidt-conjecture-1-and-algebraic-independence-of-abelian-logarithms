import Q484.HeightFull.RankStopSectionCenter
import Q484.HeightFull.RankStopSectionTorsionMark
namespace Q484.Height
open ComplexFactor MarkedProjection Q484.HeightFull
variable {I U H A L C : Type} [LinearOrder I] [AddCommGroup U] [AddCommGroup H]
  [AddCommGroup A] [Field L] [Algebra L ℂ] [AddCommGroup C]
    {ι : A →+ C} {u : ℂ →+ C} {Λ η : ℤ × ℤ →+ ℂ}
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
theorem rankStopSectionTorsionCenter {N : ℕ} [NeZero N] (D : SigmaExtension A L)
    (V : D.model.Coordinates ι u Λ η)
    (φ : H →+ A) (π : I → U →+ H) (mark : ∀ i : I, upperMarks i → H)
    {Tor : ∀ i : I, upperMarks i → Type} [∀ i j, AddCommGroup (Tor i j)]
    (πT : ∀ i j, Tor i j →+ H) (κ : ∀ i j, (πT i j).ker ≃+ Additive Lˣ)
    (S : ∀ i j, H → Tor i j) (hs : ∀ i j b, πT i j (S i j b) = b)
    (liftT : ∀ i j, U →+ Tor i j)
    (projT : ∀ i j x, πT i j (liftT i j x) = π i x)
    (hμ : ∀ i j a b, κ i j ⟨S i j a + S i j b - S i j (a+b), by
      change πT i j _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) (φ (mark i j)))
    (β : killedBy N H ≃+ ZMod N × ZMod N) (root : ZMod N ≃+ killedBy N (Additive Lˣ))
    (old : killedBy N U ≃+ TorsionCoords I N)
    (row : ∀ x i, π i (old.symm x).val = (β.symm (x.1 i)).val)
    (col : ∀ x, (old x).1 = 0 → ∀ i j, liftT i j x.val =
      ((κ i j).symm (root ((old x).2 ⟨(i,j.val),j.property⟩)).val).val)
    (hβ : ∀ v : ℤ × ℤ, ι (φ (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val) = u (Λ v / N))
    (hroot : algebraMap L ℂ ((root 1).val.toMul : L) = Complex.exp (2 * Real.pi * Complex.I / N))
    (inj : Function.Injective ι)
    (q : ∀ i, upperMarks i → ℂ) (hp : ∀ i j, ι (φ (mark i j)) = u (q i j))
    (exactness : ∀ z, u z = 0 ↔ ∃ v, Λ v = z)
    (log : A → ℂ) (law : ∀ x, u (log x) = ι x)
    (mult : ℕ) (R Q : U) (hQ : N • Q = R) (hmark : ∀ i j, π j.val R = mark i j)
    (z t : I → ℂ) (γ : PairIndex I → ℂ) (hz : ∀ i, ι (φ (π i R)) = u (z i)) :
    let lift := fun i j => (D.sectionLift (φ (mark i j)) (πT i j) (κ i j) (S i j) (hs i j) φ (hμ i j)).comp (liftT i j)
    (∀ i j, V.value (φ (mark i j)) (lift i j (mult • R)) (mult • z i) (q i j) =
      Complex.exp (centerExtend γ (.inl i) j - t i * q i j)) →
    ∃ basis : killedBy N U ≃+ TorsionCoords I N,
      (∀ x i, π i (basis.symm x).val = (β.symm (x.1 i)).val) ∧
      (∀ x, (basis x).1 = 0 → ∀ i j, lift i j x.val =
        D.model.j (φ (mark i j)) (root ((basis x).2 ⟨(i,j.val),j.property⟩)).val) ∧
      (∀ i j (x : TorsionCoords I N) (v : ℤ × ℤ), ((v.1 : ZMod N),(v.2 : ZMod N)) = x.1 i →
        V.value (φ (mark i j)) (lift i j (basis.symm x).val) (Λ v / N) (q i j) =
          Complex.exp (-(η v * (q i j / N)) + ((x.2 ⟨(i,j.val),j.property⟩).val : ℂ) *
            (2 * Real.pi * Complex.I / N))) ∧
      (∀ i j, q i j = N • (q i j / N)) ∧
      ∃ Q' : U, N • Q' = mult • R ∧ (∀ i, ι (φ (π i Q')) = u ((mult • z i) / N)) ∧
      ∀ i j, V.value (φ (mark i j)) (lift i j Q') ((mult • z i) / N) (q i j) =
        Complex.exp (centerExtend γ (.inl i) j / N - t i / N * q i j) := by
  intro lift base
  obtain ⟨a,ha⟩ := rankStopSectionTorsionMark ι u Λ exactness φ π mark β hβ q hp log law Q
    (fun i j => by rw [← map_nsmul,hQ,hmark i j])
  obtain ⟨basis,hr,hc,ht,hd⟩ := rankStopSectionTorsionActual D V φ π mark πT κ S hs liftT
    projT hμ β root old row col hβ hroot inj q hp a ha
  refine ⟨basis,hr,hc,ht,hd,?_⟩
  have period (i : I) : ∃ v, Λ v = z i - N • log (φ (π i Q)) := by
    apply (exactness _).mp
    rw [map_sub,map_nsmul,law,← map_nsmul,← map_nsmul,← map_nsmul,hQ,hz,sub_self]
  choose v hv using period
  let y : TorsionCoords I N := (fun i => ((v i).1,(v i).2),0)
  let Q₁ := mult • (Q + (basis.symm y).val)
  have h₁ : N • Q₁ = mult • R := by
    unfold Q₁
    have hn : N • (basis.symm y).val = 0 := (basis.symm y).property
    rw [smul_comm,smul_add,hn,add_zero,hQ]
  have hval (i : I) : ι (φ (π i Q₁)) = u ((mult • z i) / N) := by
    unfold Q₁
    rw [map_nsmul,map_nsmul,map_nsmul,map_add,hr,map_add,map_add]
    have eq : ι (φ (β.symm (y.1 i)).val) = u (Λ (v i) / N) := hβ (v i)
    rw [eq,hv,← law,← map_add,← map_nsmul,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,sub_div,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N)),add_sub_cancel,mul_div_assoc]
  have hzero (x) (hx : (basis x).1 = 0) (i : I) : π i x.val = 0 := by
    rw [← basis.symm_apply_apply x,hr,hx,Pi.zero_apply,map_zero]
    rfl
  have proj (i) (j : upperMarks i) (x : U) : D.model.π (φ (mark i j)) (lift i j x) = φ (π i x) :=
    rankStopSectionLift D _ _ _ _ _ _ (hμ i j) _ _ (projT i j) x
  obtain ⟨b,hb⟩ := rankStopSectionCenter (fun _ => D.model) (fun _ => V) φ π mark lift proj
    root hroot basis hzero hc (mult • R) Q₁ h₁ (fun i => mult • z i) t γ q hp hval base
  refine ⟨Q₁ + (basis.symm (0,b)).val,hb.1,?_,hb.2.2⟩
  intro i
  exact (congrArg (fun x => ι (φ x)) (hb.2.1 i)).trans (hval i)
#print axioms rankStopSectionTorsionCenter
end Q484.Height
