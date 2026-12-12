package Example

object TypDemo {

  import Preamble.*

  type `false` = Boolean

  type tFalse = `false`

  type idFn = Boolean => Boolean

  type get1st = Boolean => Boolean => Boolean

  type apply1stOn2ndFn = (Boolean => Boolean) => Boolean => Boolean

  object InDSub {

    type boolType = { type Type = Boolean }

    type fnType = { type Type = idFn }

    type boundedMember = { type Type >: Nothing <: Boolean }

    type lowerBoundedMember = { type Type >: Boolean }

    type abstractMember = { type Type }

    type dependentId = (x: abstractMember) => x.Type => x.Type

    type dependentType = (x: abstractMember) => { type Type = x.Type }

    type capturedId = (x: abstractMember) => abstractMember => x.Type => x.Type

    type boundedDependentId = (x: boundedMember) => x.Type => Boolean

    type selectedBool = TrmDemo.InDSub.boolType.Type

    type selectedFn = TrmDemo.InDSub.fnType.Type
  }

  object InSysDDiamond {

    type aAnd = Boolean & idFn
    type aOr = Boolean | idFn
    type b1 = aOr | InDSub.boolType
    type b2 = aOr | get1st

    // A common carrier keeps the shared bounds available on a union-valued path.
    trait HasType {
      type Type >: aAnd <: b1 | b2
    }

    type m1 = HasType { type Type >: Boolean <: b1 }
    type m2 = HasType { type Type >: idFn <: b2 }
    type mAnd = m1 & m2
    type mOr = m1 | m2
    type mergedAnd = HasType { type Type >: aOr <: b1 & b2 }
    type mergedOr = HasType

    type f1 = Boolean => b1
    type f2 = idFn => b2
    type fnAnd = f1 & f2
    type fnOr = f1 | f2
    type wideMeetResult = aOr => b1 & b2
    type wideJoinResult = aOr => b1 | b2

    type depCov = (x: m1) => x.Type
    type memberFns = (m1 => b1) & (m2 => b2)
    type depAnd = depCov & (m2 => b2)
    type depOr = depCov | (m2 => b2)
    type depWide = (x: mOr) => x.Type

    type depContra = (x: m1) => x.Type => Boolean
    type depInv = (x: m1) => HasType { type Type = x.Type }
    type depContraInv = (x: m1) => ({ type Type = x.Type }) => Boolean
    type depSelf = InDSub.dependentId

    type badMember = InDSub.boolType & InDSub.fnType
    type conflictingFns = (Boolean => InDSub.boolType) & (Boolean => InDSub.fnType)
    type nestedBoolType = InDSub.boolType & { type Type = InDSub.boolType }
    type dependentOverload = (Any => Boolean) & ((a: InDSub.boolType) => a.Type)

    type badBound = { type Type >: InDSub.boolType <: InDSub.fnType }
    type depBadUpper = (x: badBound) => InDSub.fnType => Boolean
    type depBadMid = (x: badBound) => x.Type => Boolean
    type depBadLower = (x: badBound) => InDSub.boolType => Boolean
  }
}
