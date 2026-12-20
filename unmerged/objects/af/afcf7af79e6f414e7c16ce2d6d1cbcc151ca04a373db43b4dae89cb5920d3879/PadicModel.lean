import Q484.Eight3.PadicEntryEndpoint
import Q484.CMGrid25.FamilyModel
import Q484.Eight3.EntryIrr
import Q484.Eight3.EntrySigned
import Q484.Eight3.AllCharacters
import Q484.Eight3.ActualField
import Q484.Eight3.ActualSigned

namespace Q484.Signed
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Mixed Q484.Rank
open scoped Classical
local instance cmPadicModelPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

set_option maxHeartbeats 8000000 in
theorem cm_padic_model_endpoint {I : Type} {ι : I → Type}
    [∀ i, Fintype (ι i)]
    [∀ s : Finset I, LinearOrder (Σ i : ↥s, ι i.val)]
    [∀ s : Finset I, Fintype (Col (Σ i : ↥s, ι i.val) (PairIndex (Σ i : ↥s, ι i.val)))]
    [∀ s : Finset I, DecidableEq (Col (Σ i : ↥s, ι i.val) (PairIndex (Σ i : ↥s, ι i.val)))]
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
    {C G : Type*} [Field C] [CharZero C] [Group G]
    (bar : C ≃ₐ[ℚ] C) (hinv : Function.Involutive bar)
    (fixed : ∀ a : C, bar a = a → ∃ b : ℚ, algebraMap ℚ C b = a)
    (imag : C) (hz : imag ≠ 0) (hs : bar imag = -imag)
    (χ : I → G →* C)
    (HomSpace : I → I → Type*) [∀ i j, AddCommGroup (HomSpace i j)] [∀ i j, Module C (HomSpace i j)]
    (conjHom : ∀ i j, HomSpace i j →+ HomSpace i j) (invol : ∀ i j, Function.Involutive (conjHom i j))
    (semi : ∀ i j (a : C) (x : HomSpace i j), conjHom i j (a • x) = bar a • conjHom i j x)
    (comp : ∀ i j, χ i = χ j → ∃ x : HomSpace i j, x ≠ 0)
    (sep : ∀ i j, i ≠ j → ∀ x : HomSpace i j, conjHom i j x = x → x = 0)
    {U : I → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℚ (U i)]
    [∀ i, Module C (U i)] [∀ i, IsScalarTower ℚ C (U i)]
    (τ : ∀ i, U i →+ U i) (hτ : ∀ i (a : C) (x : U i), τ i (a • x) = bar a • τ i x)
    (pts : ∀ i, ι i → U i) (hu : ∀ i j, τ i (pts i j) = pts i j)
    (free : ∀ i, LinearIndependent ℚ (pts i))
    [Module C (TensorProduct ℤ ℚ E'.toAffine.Point)]
    [IsScalarTower ℚ C (TensorProduct ℤ ℚ E'.toAffine.Point)]
    (transport : ∀ i, U i →ₗ[C] TensorProduct ℤ ℚ E'.toAffine.Point)
    (hf : ∀ i, Function.Injective (transport i))
    (ρ : G → Module.End C (TensorProduct ℤ ℚ E'.toAffine.Point))
    (eigen : ∀ g i j, ρ g (transport i (pts i j)) = χ i g • transport i (pts i j))
    (image : ∀ i j, transport i (pts i j) = rationalTensor E'.toAffine.Point
      ((D i).isog.φ (bernardiShortPoint (W i) (D i).hW K (v i j))))
    (H : ∀ i, Sym2 (ι i) → K)
    (hH : ∀ i a c, H i s(a,c) = heightPolar ((D i).result g hg ha' h1' h3').height (v i a) (v i c))
    [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)]
    (J P Q T : Matrix (Fin 2) (Fin 2) K) {a b : K} (hab : a ≠ b)
    (act : J * !![a,0;0,b] = !![a,0;0,b] * J ∨ J * !![a,0;0,b] = !![b,0;0,a] * J)
    (htr : J.trace ∈ (⊥ : IntermediateField F K))
    (hd : J.det ∈ (⊥ : IntermediateField F K)) (hne : J.det ≠ 0)
    (hp : P ∈ cmMatrices (⊥ : IntermediateField F K).toSubfield)
    (hq : Q ∈ cmMatrices (⊥ : IntermediateField F K).toSubfield)
    (ht : T = Q * J * P)
    (cup : I → F) (hcup : ∀ i, cup i ≠ 0)
    (index : I → ℕ) (hindex : ∀ i, index i ≠ 0)
    (hp₂ : 2 < p.val)
    (aₚ : I → ℤ) (ha : ∀ i, (p.val : ℤ) ∣ aₚ i)
    (A₀ B₀ C₀ D₀ : I → ℚ_[p.val])
    (tr : ∀ i, A₀ i + D₀ i = (aₚ i : ℚ_[p.val]) / p.val)
    (det : ∀ i, A₀ i * D₀ i - B₀ i * C₀ i = 1 / (p.val : ℚ_[p.val]))
    {E : Type*} {Src : I → Type*}
    (frob : E → E) (ψ : ∀ i, Src i → Src i)
    (f conjMap : ∀ i, Src i → E)
    (red : ∀ i x, frob (f i x) = conjMap i (ψ i x))
    (coh : ∀ i, (Src i → E) → Matrix (Fin 2) (Fin 2) K)
    (σ : F ≃+* F)
    (left : ∀ i, coh i (frob ∘ f i) = coh i (f i) * T)
    (right : ∀ i, coh i (conjMap i ∘ ψ i) = (fun i : I => !![(((algebraMap ℚ_[p.val] K) (A₀ i)) : K),(((algebraMap ℚ_[p.val] K) (C₀ i)) : K);(((algebraMap ℚ_[p.val] K) (B₀ i)) : K),(((algebraMap ℚ_[p.val] K) (D₀ i)) : K)]) i * coh i (conjMap i))
    (basis : ∀ i, coh i (f i) =
      (algebraMap F K).mapMatrix !![((D i).result g hg ha' h1' h3').l,((D i).result g hg ha' h1' h3').μ;0,(((D i).result g hg ha' h1' h3').r : F)/((D i).result g hg ha' h1' h3').l])
    (conjugate : ∀ i, coh i (conjMap i) =
      (algebraMap F K).mapMatrix !![σ (((D i).result g hg ha' h1' h3').l),σ (((D i).result g hg ha' h1' h3').μ);0,σ ((((D i).result g hg ha' h1' h3').r : F))/σ (((D i).result g hg ha' h1' h3').l)])
    (supply : ∀ s : Finset I, Nonempty (Σ i : ↥s, ι i.val) →
      CMPhysicalModelSupply (fun i : ↥s => W i.val) p K F E'
        (fun i => D i.val) g hg ha' h1' h3' (fun i => v i.val)) :
    let l := fun i => (-2 : matrixField F T) / algebraMap F (matrixField F T) (cup i)
    let m := fun i => (index i : matrixField F T)
    let data := fun i => (D i).result g hg ha' h1' h3'
    ∃ A B : I → matrixField F T,
    (∀ i, (A i : K) = (algebraMap ℚ_[p.val] K) (A₀ i)) ∧ (∀ i, (B i : K) = (algebraMap ℚ_[p.val] K) (B₀ i)) ∧
    ∃ frame : ∀ s : Finset I, ((Σ i : ↥s, ι i.val) → K) → MarkIndex (Σ i : ↥s, ι i.val) (PairIndex (Σ i : ↥s, ι i.val)) → K,
      (∀ s : Finset I, IsPhysicalCMFrame (fun i : ↥s => W i.val) p K F E'
        (fun i => D i.val) g hg ha' h1' h3' (fun i => v i.val) (frame s)) ∧
      (
        let q := fun i => (data i).q ∘ v i
        let u := fun i => (p.val : matrixField F T) - ((aₚ i : matrixField F T) - 1)^2
        let w := fun i => 2 - (aₚ i : matrixField F T)
        let z := fun _ : I => (1 - (p.val : matrixField F T)) / p.val
        let y := fun j : I × Bool =>
          let i := j.1
          let c := if j.2 then signedSlope (A i) (B i) (w i) (z i)
            else signedSlope (A i) (B i) (u i) (w i)
          ((l i : K) • ((Matrix.of fun a b => H i s(a,b)) +
            (c : K) • Matrix.vecMulVec (q i) (q i))).det / (m i : K) ^ 2
        (∃ r : Option (I × Bool), AlgebraicIndependent (matrixField F T)
          (fun j : {j : I × Bool // some j ≠ r} => y j.val)) ∧
        Set.Subsingleton {j | y j = 0} ∧
        (∀ i, matrixField F ((fun i : I => !![(((algebraMap ℚ_[p.val] K) (A₀ i)) : K),(((algebraMap ℚ_[p.val] K) (C₀ i)) : K);(((algebraMap ℚ_[p.val] K) (B₀ i)) : K),(((algebraMap ℚ_[p.val] K) (D₀ i)) : K)]) i) = matrixField F T) ∧
        (let E := algebraicClosure (matrixField F T) K;
        ∀ {i j : I} {W : Submodule E (ι i → E)} {U : Submodule E (ι j → E)}
          [Nonempty (Fin (Module.finrank E W))] [Nonempty (Fin (Module.finrank E U))]
          {c d : E},
          cmFormValue (cmColumns (Module.finBasis E W)) c (q i) (H i) = 0 →
          cmFormValue (cmColumns (Module.finBasis E U)) d (q j) (H j) = 0 →
          (⟨i,W,c⟩ : Σ k, Submodule E (ι k → E) × E) = ⟨j,U,d⟩) ∧
        let D := matrixField F T
        let slope := fun (i : I) (s : Bool) => algebraMap D D
          (if s then signedSlope (A i) (B i) (w i) (z i) else signedSlope (A i) (B i) (u i) (w i))
        ∀ {i j : I} {W : Submodule ℚ (ι i → ℚ)} {U : Submodule ℚ (ι j → ℚ)}
          {s t : Bool}, W ≠ ⊥ → U ≠ ⊥ →
          cmFormValue (cmColumns (Module.finBasis D (cmRationalExtension D W)))
            (slope i s) (q i) (H i) = 0 →
          cmFormValue (cmColumns (Module.finBasis D (cmRationalExtension D U)))
            (slope j t) (q j) (H j) = 0 →
          (⟨i,W,s⟩ : Σ k, Submodule ℚ (ι k → ℚ) × Bool) = ⟨j,U,t⟩) := by
  obtain ⟨A,B,hA,hB,frame,physical,finish⟩ := cm_padic_entry_endpoint W p K F E' D g hg ha' h1' h3' v
    bar hinv fixed imag hz hs χ HomSpace conjHom invol semi comp sep τ hτ pts hu free
    transport hf ρ eigen image H hH J P Q T hab act htr hd hne hp hq ht
    cup hcup index hindex hp₂ aₚ ha A₀ B₀ C₀ D₀ tr det
    frob ψ f conjMap red coh σ left right basis conjugate
  exact ⟨A,B,hA,hB,frame,physical,finish
    (cm_family_model_grids W p K F E' D g hg ha' h1' h3' v frame physical supply)⟩

end Q484.Signed
