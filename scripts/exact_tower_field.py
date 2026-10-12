"""Small exact number-field towers for the explicit split-first construction.

Coefficients use Fraction; each extension is represented in its power basis.
Defining polynomials must be irreducible (certified separately by the caller).
No floating point is used in arithmetic, inverses, or relative norms.
"""
from fractions import Fraction


class Tower:
    def __init__(self, name, polynomial, base=None):
        self.name, self.base = name, base
        cast = base if base is not None else Fraction
        self.polynomial = tuple(cast(c) for c in polynomial)
        self.degree = len(polynomial)-1
        if self.polynomial[-1] != cast(1):
            raise ValueError('defining polynomial must be monic')
        self.zero, self.one = self(0), self(1)
        self.generator = Element(self, [cast(0), cast(1)])

    def __call__(self, value):
        if isinstance(value, Element) and value.field is self:
            return value
        cast = self.base if self.base is not None else Fraction
        return Element(self, [cast(value)])


class Element:
    def __init__(self, field, coefficients):
        self.field = field
        cast = field.base if field.base is not None else Fraction
        coeff = [cast(c) for c in coefficients]
        coeff += [cast(0)]*max(0, field.degree-len(coeff))
        for j in range(len(coeff)-1, field.degree-1, -1):
            for k in range(field.degree):
                coeff[j-field.degree+k] -= coeff[j]*field.polynomial[k]
        self.coefficients = tuple(coeff[:field.degree])

    def __eq__(self, other):
        try:
            return self.coefficients == self.field(other).coefficients
        except (TypeError, ValueError):
            return False

    def __bool__(self):
        return any(self.coefficients)

    def __neg__(self):
        return Element(self.field, [-c for c in self.coefficients])

    def __add__(self, other):
        try:
            other = self.field(other)
        except (TypeError, ValueError):
            return NotImplemented
        return Element(self.field, [a+b for a, b in zip(self.coefficients, other.coefficients)])

    __radd__ = __add__

    def __sub__(self, other):
        return self+-other

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        try:
            other = self.field(other)
        except (TypeError, ValueError):
            return NotImplemented
        cast = self.field.base if self.field.base is not None else Fraction
        result = [cast(0)]*(2*self.field.degree-1)
        for i, a in enumerate(self.coefficients):
            for j, b in enumerate(other.coefficients):
                result[i+j] += a*b
        return Element(self.field, result)

    __rmul__ = __mul__

    def __pow__(self, power):
        if power < 0:
            return self.inverse()**(-power)
        result, factor = self.field.one, self
        while power:
            if power & 1:
                result *= factor
            factor *= factor
            power >>= 1
        return result

    def multiplication_matrix(self):
        columns = [(self*self.field.generator**j).coefficients for j in range(self.field.degree)]
        return [list(row) for row in zip(*columns)]

    def inverse(self):
        if not self:
            raise ZeroDivisionError()
        cast = self.field.base if self.field.base is not None else Fraction
        matrix = self.multiplication_matrix()
        for j, row in enumerate(matrix):
            row.append(cast(j == 0))
        for j in range(self.field.degree):
            pivot = next(i for i in range(j, self.field.degree) if matrix[i][j])
            matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
            scalar = matrix[j][j]
            matrix[j] = [c/scalar for c in matrix[j]]
            for i in range(self.field.degree):
                if i != j:
                    scalar = matrix[i][j]
                    matrix[i] = [a-scalar*b for a, b in zip(matrix[i], matrix[j])]
        return Element(self.field, [row[-1] for row in matrix])

    def __truediv__(self, other):
        return self*self.field(other).inverse()

    def __rtruediv__(self, other):
        return self.field(other)*self.inverse()

    def relative_norm(self):
        cast = self.field.base if self.field.base is not None else Fraction
        matrix, det = self.multiplication_matrix(), cast(1)
        for j in range(self.field.degree):
            pivot = next((i for i in range(j, self.field.degree) if matrix[i][j]), None)
            if pivot is None:
                return cast(0)
            if pivot != j:
                matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
                det = -det
            scalar = matrix[j][j]
            det *= scalar
            for i in range(j+1, self.field.degree):
                factor = matrix[i][j]/scalar
                for k in range(j+1, self.field.degree):
                    matrix[i][k] -= factor*matrix[j][k]
        return det

    def rational_norm(self):
        norm = self.relative_norm()
        return norm.rational_norm() if isinstance(norm, Element) else norm

    def serialize(self):
        return [c.serialize() if isinstance(c, Element) else str(c)
                for c in self.coefficients]
