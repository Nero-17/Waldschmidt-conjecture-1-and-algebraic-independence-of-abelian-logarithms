import Q484.SignedFull.CMGridConjugate37
import Q484.SignedFull.CMGridFamilyChange36
import Q484.SignedFull.CMTripleBasis22
import Q484.SignedFull.ArbitraryGridMarks
import Q484.SignedFull.CharacterAll
import Q484.SignedFull.CommonFieldIsogeny
import Q484.SignedFull.FamilyTheorem
import Q484.SignedFull.RationalTriplePull

namespace Q484.Signed
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Mixed Q484.Rank
open scoped Classical TensorProduct Matrix

local instance fullGridActionPrime38 (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
theorem cmGridAction38 {I : Type} {ι : I → Type} [∀ i, Nonempty (ι i)] [∀ i, DecidableEq (ι i)]
    [∀ i, Fintype (ι i)]
    (W : I → WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    (F : Subfield K) [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
    (E' : WeierstrassCurve K) [E'.IsElliptic]
    [∀ i q, TopologicalSpace (bernardiFibre (W i) q)]
    (D : ∀ i, SigmaBernardiData (W i) p K F E')
    (g : Kˣ →* Multiplicative K) (hg : NormalizedLog p.val (RingHom.id K) g)
    (ha' : E'.a₂ ∈ F) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)
    (v : ∀ i, ι i → ((W i).map (Int.castRingHom ℚ)).Point)
    (tests : ∀ s : Finset I, ∃ _order : LinearOrder (Σ i : ↥s, ι i.val),
      letI := _order
      letI := colFintype (Σ i : ↥s, ι i.val) (PairIndex (Σ i : ↥s, ι i.val))
      CMFiniteGridTests (ι := fun i : ↥s => ι i.val) (fun i => W i.val) p K F E'
        (fun i => D i.val) g hg ha' h1' h3' (fun i => v i.val))
    (H : ∀ i, Sym2 (ι i) → K)
    (hH : ∀ i a c, H i s(a,c) = heightPolar ((D i).result g hg ha' h1' h3').height (v i a) (v i c))
    (odd : 2 < p.val) (ap : I → ℤ) (hss : ∀ i, (p.val : ℤ) ∣ ap i)
    (b : ∀ i, Module.Basis (ι i) ℤ (((W i).map (Int.castRingHom ℚ)).Point ⧸
      Submodule.torsion ℤ ((W i).map (Int.castRingHom ℚ)).Point))
    (hv : ∀ i j, (Submodule.torsion ℤ _).mkQ (v i j) = b i j)
    {L G : Type} [Field L] [Algebra ℚ L] [Group G]
    [Module L (ℚ ⊗[ℤ] E'.toAffine.Point)] [IsScalarTower ℚ L (ℚ ⊗[ℤ] E'.toAffine.Point)]
    (σ : L ≃ₐ[ℚ] L) (hinv : Function.Involutive σ)
    (hfix : ∀ a : L, σ a = a → ∃ b : ℚ, algebraMap ℚ L b = a)
    (hσ : ∃ x : L, σ x ≠ x) :
    let V := ℚ ⊗[ℤ] E'.toAffine.Point
    let P := fun i j => rationalTensor E'.toAffine.Point
      ((D i).isog.φ (bernardiShortPoint (W i) (D i).hW K (v i j)))
    ∀ τ : I → V →+ V, (∀ i (a : L) (x : V), τ i (a • x) = σ a • τ i x) →
      (∀ i j, τ i (P i j) = P i j) →
      ∀ χ : I → G →* L, ∀ ρ : G → Module.End L V,
      (∀ g i j, ρ g (P i j) = χ i g • P i j) →
      ∀ (Hom : I → I → Type*) [∀ i j, AddCommGroup (Hom i j)] [∀ i j, Module L (Hom i j)]
        {Γ : Type} [Group Γ] [∀ i j, DistribMulAction Γ (Hom i j)]
        (incl : G →* Γ) (z : Γ) (hz : z * z = 1)
        (normal : ∀ g : G, ∃ h : G, incl h = z⁻¹ * incl g * z)
        (linear : ∀ i j (g : G) (a : L) (w : Hom i j), incl g • (a • w) = a • (incl g • w))
        (semi : ∀ i j (a : L) (w : Hom i j), z • (a • w) = σ a • (z • w)),
        ∀ comp : ∀ i j, Hom i j, (∀ i j, i ≠ j → comp i j ≠ 0) →
        (∀ i j g, χ j g • (incl g • (comp i j)) = χ i g • comp i j) →
        (∀ i j, i ≠ j → ∀ w : Hom i j, (∀ g, incl g • w = w) → z • w = w → w = 0) →
      let E := fun i => (bernardiCurve (W i)).map (algebraMap ℚ K)
      ∀ (σp : ∀ i, SigmaBernardiIsogeny (E i) E' F → SigmaBernardiIsogeny (E i) E' F)
    (pull dual : ∀ i, SigmaBernardiIsogeny (E i) E' F → Matrix (Fin 2) (Fin 2) F)
    (hdual : ∀ i g, dual i g * pull i g = (@Fintype.card _ g.kernel : F) • 1)
    (T : Matrix (Fin 2) (Fin 2) K) (Ti : I → Matrix (Fin 2) (Fin 2) K)
    (nat : ∀ i g, ∀ v : Fin 2 → K,
      (algebraMap F K).mapMatrix (pull i g) *ᵥ (T *ᵥ v) =
      Ti i *ᵥ ((algebraMap F K).mapMatrix (pull i (σp i g)) *ᵥ v))
    (J P₀ Q₀ Dσ : Matrix (Fin 2) (Fin 2) K) {a b : K} (hab : a ≠ b)
    (conj : Dσ = !![a,0;0,b] ∨ Dσ = !![b,0;0,a])
    (cmNat : ∀ v : Fin 2 → K, !![a,0;0,b] *ᵥ (J *ᵥ v) = J *ᵥ (Dσ *ᵥ v))
    (htr : J.trace ∈ (⊥ : IntermediateField F K))
    (hd : J.det ∈ (⊥ : IntermediateField F K)) (hne : J.det ≠ 0)
    (hp : P₀ ∈ cmMatrices (⊥ : IntermediateField F K).toSubfield)
    (hq : Q₀ ∈ cmMatrices (⊥ : IntermediateField F K).toSubfield)
    (ht : T = Q₀ * J * P₀),
      CMFamilyTheorem F T Ti (fun i => ((D i).result g hg ha' h1' h3').q ∘ v i) H p.val ap ∧
      let M := algebraicClosure (matrixField F T) K
      ∀ {i j : I} {A : Submodule M (ι i → M)} {B : Submodule M (ι j → M)}
        {κ τ' : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
        [Fintype τ'] [DecidableEq τ'] [Nonempty τ']
        (a' : Module.Basis κ M A) (b' : Module.Basis τ' M B) {c e : M},
        cmFormValue (cmColumns a') c (((D i).result g hg ha' h1' h3').q ∘ v i) (H i) = 0 →
        cmFormValue (cmColumns b') e (((D j).result g hg ha' h1' h3').q ∘ v j) (H j) = 0 →
        (⟨i,A,c⟩ : Σ k, Submodule M (ι k → M) × M) = ⟨j,B,e⟩ := by
  intro V P τ hτ hP χ ρ he Hom _ _ Γ _ _ incl z hz normal linear semi comp hne law separate
  let action (i j : I) (g : G) : Module.End L (Hom i j) :=
    { toFun := fun w => incl g • w
      map_add' := fun x y => smul_add _ x y
      map_smul' := fun a w => linear i j g a w }
  let conj (i j : I) : Hom i j →+ Hom i j :=
    { toFun := fun w => z • w
      map_zero' := smul_zero z
      map_add' := fun x y => smul_add _ x y }
  have inv (i j : I) : Function.Involutive (conj i j) := by
    intro w
    change z • z • w = w
    rw [← mul_smul,hz,one_smul]
  choose twist htwist using normal
  have transport (i j : I) (g : G) (w : Hom i j) :
      action i j g (conj i j w) = conj i j (action i j (twist g) w) := by
    change incl g • z • w = z • incl (twist g) • w
    rw [← mul_smul,← mul_smul,htwist,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
  exact cmGridConjugate37 W p K F E' D g hg ha' h1' h3' v tests H hH odd ap hss b hv
    σ hinv hfix hσ τ hτ hP χ ρ he Hom action conj inv semi twist transport comp hne law separate

#print axioms cmGridAction38
end Q484.Signed
