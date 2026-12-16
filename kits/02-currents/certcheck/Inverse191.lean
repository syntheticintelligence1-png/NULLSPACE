import Data191
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin

namespace Minor191
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

theorem prime191 : Nat.Prime 191 := by decide +kernel

def digit (code i : ℕ) : ℕ := (code >>> (8*i)) % 256
def entry (code i j : ℕ) : ℕ := digit code (15*i+j)

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

theorem cast_total (f : ℕ → ℕ) (n : ℕ) :
    ((total f n : ℕ) : ZMod 191) = ∑ i : Fin n, (f i.val : ZMod 191) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, Nat.cast_add, ih, Fin.sum_univ_castSucc]
    rfl

abbrev Mat := Matrix (Fin 15) (Fin 15) (ZMod 191)
def liftRows (f : ℕ → ℕ → ℕ) : Mat := Matrix.of fun i j => (f i.val j.val : ZMod 191)
def minor : Mat := liftRows (entry tableCode)
def candidate : Mat := liftRows (entry inverseCode)

theorem dot_certificate : ∀ i j : Fin 15,
    total (fun k => entry inverseCode i.val k * entry tableCode k j.val) 15 % 191 =
      if i = j then 1 else 0 := by decide +kernel

theorem left_inverse : candidate * minor = 1 := by
  ext i j
  have h := congrArg (fun z : ℕ => (z : ZMod 191)) (dot_certificate i j)
  rw [Matrix.mul_apply, Matrix.one_apply]
  simpa only [ZMod.natCast_mod, cast_total, Nat.cast_mul, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, candidate, minor, liftRows, Matrix.of_apply] using h

end Minor191
#print axioms Minor191.prime191
#print axioms Minor191.dot_certificate
#print axioms Minor191.left_inverse
