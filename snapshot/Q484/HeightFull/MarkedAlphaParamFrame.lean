import Q484.HeightFull.MarkedAlphaParam

namespace Q484.HeightGrid
open Q484.Height Q484.Signed Q484.Crystal
noncomputable section
variable {I J U T K : Type} [Field K]

def frameAlphaIndex (a : U ↪ I × Fin 2) (b : T ↪ J) :
    U ⊕ T → Option (MarkIndex I J)
  | .inl i => some (.inl (a i))
  | .inr j => some (.inr (b j))

theorem frameAlphaParam (a : U ↪ I × Fin 2) (b : T ↪ J)
    (row col : J → I) (n₀ : ℕ) (hn : (n₀ : K) ≠ 0) (Γ : U ⊕ T → K) :
    ∃ x, Γ = chartArgument row col n₀ x ∘ frameAlphaIndex a b := by
  apply exists_chartArgument row col n₀ hn
  · rintro (i|j) h <;> cases h
  · rintro (i|j) (k|l) h <;> simp [frameAlphaIndex] at h <;> subst_vars <;> rfl

def pairAlphaIndex [LinearOrder I] (a : U ↪ I) (b : T ↪ PairIndex I) :
    U ⊕ T → Option (MarkIndex I (PairIndex I)) :=
  frameAlphaIndex ⟨fun i => (a i,0),fun _ _ h => a.injective (congrArg Prod.fst h)⟩ b

theorem pairAlphaParam [LinearOrder I] (a : U ↪ I) (b : T ↪ PairIndex I)
    (n₀ : ℕ) (hn : (n₀ : K) ≠ 0) (Γ : U ⊕ T → K) :
    ∃ x, Γ = chartArgument (fun e : PairIndex I => e.val.1) (fun e => e.val.2)
      n₀ x ∘ pairAlphaIndex a b :=
  frameAlphaParam ⟨fun i => (a i,0),fun _ _ h => a.injective (congrArg Prod.fst h)⟩ b
    _ _ n₀ hn Γ

def diagonalAlpha [LinearOrder I] (b : T ↪ I) : T ↪ PairIndex I :=
  ⟨fun j => ⟨(b j,b j),le_rfl⟩,fun _ _ h => b.injective
    (congrArg (fun e : PairIndex I => e.val.1) h)⟩

#print axioms frameAlphaParam
#print axioms pairAlphaParam

def optionAlphaIndex : U ⊕ T → Option (MarkIndex (Option U) T) :=
  frameAlphaIndex ⟨fun i => (some i,0),fun _ _ h =>
    Option.some.inj (congrArg Prod.fst h)⟩ (Function.Embedding.refl T)

theorem optionAlphaParam (Γ : U ⊕ T → K) :
    ∃ x : MarkParam (Option U) T → K,
      Γ = chartArgument (fun _ => none) (fun _ => none) 1 x ∘ optionAlphaIndex :=
  frameAlphaParam ⟨fun i => (some i,0),fun _ _ h =>
    Option.some.inj (congrArg Prod.fst h)⟩ (Function.Embedding.refl T)
    _ _ 1 (by simp) Γ

#print axioms optionAlphaParam
end
end Q484.HeightGrid
