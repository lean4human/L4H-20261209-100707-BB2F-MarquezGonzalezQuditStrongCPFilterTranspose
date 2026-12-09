import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/- The square-matrix amplification and Kraus construction specialize
Alex Meiburg's Physlib MatrixMap definitions as used in TrureTuring.
Copyright (c) 2025 Alex Meiburg. Licensed under Apache-2.0. -/

open scoped BigOperators ComplexOrder Matrix

abbrev MarquezGonzalezStrongFilter.Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

open MarquezGonzalezStrongFilter

abbrev MarquezGonzalezStrongFilter.Map (d : ℕ) := Mat d →ₗ[ℂ] Mat d

/-- The amplification by the identity on `n × n` matrices. Its product basis is
reindexed from pairs of matrix-unit indices to matrix units on `Fin d × Fin n`. -/
noncomputable def MarquezGonzalezStrongFilter.amplify {d : ℕ} (F : Map d) (n : ℕ) :
    Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ →ₗ[ℂ]
      Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ :=
  let tensorBasis := Module.Basis.tensorProduct
    (Matrix.stdBasis ℂ (Fin d) (Fin d)) (Matrix.stdBasis ℂ (Fin n) (Fin n))
  let productBasis := Matrix.stdBasis ℂ (Fin d × Fin n) (Fin d × Fin n)
  let reindex := Equiv.prodProdProdComm (Fin d) (Fin d) (Fin n) (Fin n)
  let tensorMap := TensorProduct.map F (LinearMap.id : Map n)
  Matrix.toLin productBasis productBasis
    (Matrix.reindex reindex reindex (LinearMap.toMatrix tensorBasis tensorBasis tensorMap))

/-- Complete positivity requires positivity of every finite amplification. -/
def MarquezGonzalezStrongFilter.IsCP {d : ℕ} (F : Map d) : Prop :=
  ∀ (n : ℕ) ⦃X : Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ⦄,
    X.PosSemidef → (amplify F n X).PosSemidef

def MarquezGonzalezStrongFilter.IsUnitalChannel {d : ℕ} (F : Map d) : Prop :=
  (IsCP F ∧ ∀ X, Matrix.trace (F X) = Matrix.trace X) ∧ F 1 = 1

/-- A completely positive filter with a two-sided completely positive inverse. -/
def MarquezGonzalezStrongFilter.HasCPInverse {d : ℕ} (F : Map d) : Prop :=
  IsCP F ∧ ∃ G : Map d, IsCP G ∧ (∀ X, G (F X) = X) ∧ (∀ X, F (G X) = X)

/-- The complex-linear map associated with a finite Kraus family. -/
noncomputable def MarquezGonzalezStrongFilter.ofKraus {d : ℕ} {S : Type} [Fintype S]
    (K : S → Mat d) : Map d :=
  ∑ i : S, {
    toFun X := K i * X * (K i)ᴴ
    map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
    map_smul' c X := by rw [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]
  }

/-- Márquez González, arXiv:2609.18803v1, §VI, Eq. (47), with the channel
transpose given by §II.D, Eqs. (15)–(16). -/
def wishpool_target_prop : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∀ F : MarquezGonzalezStrongFilter.Map d, MarquezGonzalezStrongFilter.IsUnitalChannel F →
      ∀ (S : Type) [Fintype S] (K : S → MarquezGonzalezStrongFilter.Mat d),
        F = MarquezGonzalezStrongFilter.ofKraus K →
        ∃ L R : MarquezGonzalezStrongFilter.Map d,
          MarquezGonzalezStrongFilter.HasCPInverse L ∧
          MarquezGonzalezStrongFilter.HasCPInverse R ∧
          MarquezGonzalezStrongFilter.ofKraus (fun i => (K i)ᵀ) = L ∘ₗ F ∘ₗ R
