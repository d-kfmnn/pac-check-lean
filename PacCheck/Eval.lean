/-
Values of polynomials.  A valuation `σ : Nat → S` into a commutative ring gives
each variable a value.  With Boolean variables, the checker is sound for
valuations whose values are idempotent (`Idem`); `β`, the embedding of `Bool`
into a ring, turns any assignment of truth values into one (`idem_beta`).
With ordinary indeterminates, it is sound for every valuation (`Admissible`).
-/
import PacCheck.Poly
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

namespace PacCheck

/-- Embedding of `Bool` into a ring: `true` is 1 and `false` is 0. -/
def β {S : Type} [CommRing S] (b : Bool) : S := if b then 1 else 0

@[simp] theorem beta_false {S} [CommRing S] : (β false : S) = 0 := by simp [β]
@[simp] theorem beta_true  {S} [CommRing S] : (β true  : S) = 1 := by simp [β]

@[simp] theorem beta_and {S} [CommRing S] (x y : Bool) :
    (β (x && y) : S) = β x * β y := by cases x <;> cases y <;> simp [β]

@[simp] theorem beta_not {S} [CommRing S] (x : Bool) :
    (β (!x) : S) = 1 - β x := by cases x <;> simp [β]

/-- `β` takes idempotent values. -/
@[simp] theorem beta_sq {S} [CommRing S] (x : Bool) : (β x : S) ^ 2 = β x := by
  cases x <;> simp [β]

variable {S : Type} [CommRing S] {σ : Nat → S}

/-- Value of a monomial: the product of its variables. -/
def evalMono (σ : Nat → S) (m : Mono) : S := (m.map σ).prod

/-- Value of a polynomial. -/
def evalPoly (σ : Nat → S) (p : Poly) : S :=
  (p.map (fun t => (t.1 : S) * evalMono σ t.2)).sum

/-- The valuation takes idempotent values.  True of `fun v => β (f v)`;
    this is where the Booleanness of the variables is used. -/
def Idem (σ : Nat → S) : Prop := ∀ v, σ v * σ v = σ v

/-- Any valuation that factors through `β` is idempotent — the general form of
    the one Boolean fact the pipeline needs. -/
theorem idem_beta (f : Nat → Bool) : Idem (fun v => (β (f v) : S)) := by
  intro v
  cases h : f v <;> simp [h, β]

/-- What the checker needs of a valuation: idempotent values if the variables
    are Boolean (`boolean = true`), and nothing if they are ordinary
    indeterminates. -/
def Admissible (boolean : Bool) (σ : Nat → S) : Prop := boolean = true → Idem σ

theorem admissible_of_idem {boolean : Bool} (h : Idem σ) : Admissible boolean σ := fun _ => h

/-- Any valuation is admissible for ordinary indeterminates. -/
theorem admissible_false (σ : Nat → S) : Admissible false σ := fun h => by cases h

@[simp] theorem evalMono_nil : evalMono σ [] = 1 := rfl
@[simp] theorem evalMono_cons (x m) : evalMono σ (x :: m) = σ x * evalMono σ m := rfl
@[simp] theorem evalPoly_nil : evalPoly σ [] = 0 := rfl
@[simp] theorem evalPoly_cons (t p) :
    evalPoly σ (t :: p) = (t.1 : S) * evalMono σ t.2 + evalPoly σ p := rfl

/-- Component-wise variant: avoids leaving `(c, m).1` projections behind. -/
theorem evalPoly_cons' (c : Int) (m : Mono) (p : Poly) :
    evalPoly σ ((c, m) :: p) = (c : S) * evalMono σ m + evalPoly σ p := rfl

theorem evalMono_append (a b : Mono) :
    evalMono σ (a ++ b) = evalMono σ a * evalMono σ b := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih, mul_assoc]

end PacCheck
